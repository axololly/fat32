#![allow(unused)]
#![feature(str_from_utf16_endian)]
#![feature(string_from_utf8_lossy_owned)]

use std::{borrow::Cow, collections::{HashMap, HashSet}, fmt::Debug, fs::{File, OpenOptions}, io::{Cursor, Read, Seek, SeekFrom, Write}, path::{Component, Path, PathBuf}, time::SystemTime};

use binrw::{BinRead, BinReaderExt, BinWrite, BinWriterExt, binrw};
use bitflags::bitflags;
use chrono::{Datelike, Local, NaiveDate, NaiveDateTime, NaiveTime, SubsecRound, Timelike};
use fat32_raw::fat32::volume;
use itertools::Itertools;
use rootcause::{Report, Result, bail, option_ext::OptionExt};

#[derive(Debug)]
struct Superblock {
    bytes_per_sector: u16,
    sectors_per_cluster: u8,
    reserved_sectors: u16,
    num_fat_copies: u8,
    total_sectors: u32,
    sectors_per_fat: u32,
    root_dir_cluster_num: u32,
    fs_info_sector_num: u16
}

impl Superblock {
    fn parse(fp: &mut File) -> Result<Self> {
        let mut raw = vec![0u8; 50];

        fp.read_exact(&mut raw)?;

        fp.rewind()?;

        fp.seek_relative(3)?; // skips jump instruction
        fp.seek_relative(8)?; // skips OEM name

        let bytes_per_sector: u16 = fp.read_le()?;
        let sectors_per_cluster: u8 = fp.read_le()?;
        let reserved_sectors: u16 = fp.read_le()?;

        let num_fat_copies: u8 = fp.read_le()?;

        fp.seek_relative(15)?; // skips blank space

        let total_sectors: u32 = fp.read_le()?;

        let sectors_per_fat: u32 = fp.read_le()?;

        fp.seek_relative(4)?;

        let root_dir_cluster_num: u32 = fp.read_le()?;

        let fs_info_sector_num: u16 = fp.read_le()?;

        fp.rewind()?;

        Ok(Self {
            bytes_per_sector,
            sectors_per_cluster,
            reserved_sectors,
            num_fat_copies,
            total_sectors,
            sectors_per_fat,
            root_dir_cluster_num,
            fs_info_sector_num
        })
    }
}

struct Fat32 {
    fp: File,
    superblock: Superblock
}

impl Debug for Fat32 {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f
            .debug_struct("Fat32")
            .field("superblock", &self.superblock)
            .finish()
    }
}

impl Fat32 {
    fn new(mut fp: File) -> Result<Self> {
        let superblock = Superblock::parse(&mut fp)?;

        Ok(Self {
            fp,
            superblock
        })
    }

    fn validate_cluster_num(&self, cluster_num: u32) -> Result<()> {
        if cluster_num < 2 {
            panic!("cannot interact with reserved clusters 0 or 1");
        }

        let sb = &self.superblock;

        let max_clusters = self.total_clusters();

        if cluster_num >= max_clusters {
            bail!("cluster number {cluster_num} exceeds max clusters {max_clusters}");
        }

        Ok(())
    }

    fn validate_sector_num(&self, sector_num: u32) -> Result<()> {
        if sector_num >= self.superblock.total_sectors {
            bail!("sector {sector_num} is out of bounds (total: {})", self.superblock.total_sectors);
        }

        Ok(())
    }

    fn sector_size(&self) -> usize {
        self.superblock.bytes_per_sector as usize
    }

    fn cluster_size(&self) -> usize {
        self.sector_size() * self.superblock.sectors_per_cluster as usize
    }

    fn total_clusters(&self) -> u32 {
        self.superblock.total_sectors / self.superblock.sectors_per_cluster as u32
    }

    fn read_sector(&mut self, sector_num: u32) -> Result<Vec<u8>> {
        self.validate_sector_num(sector_num)?;

        let sb = &self.superblock;

        let bps = self.sector_size();

        self.fp.seek(SeekFrom::Start(bps as u64 * sector_num as u64))?;

        let mut buf = vec![0u8; bps];

        self.fp.read_exact(&mut buf)?;

        Ok(buf)
    }

    fn read_cluster(&mut self, cluster_num: u32) -> Result<Vec<u8>> {
        self.validate_cluster_num(cluster_num)?;

        let sb = &self.superblock;

        let spc = sb.sectors_per_cluster as u32;

        let sector_num = self.data_area_sector_num() + (cluster_num - 2) * spc;

        self.validate_sector_num(sector_num)?;

        let bps = sb.bytes_per_sector as u64;

        self.fp.seek(SeekFrom::Start(sector_num as u64 * bps))?;

        let mut data = vec![0u8; self.cluster_size()];

        self.fp.read_exact(&mut data)?;

        Ok(data)
    }

    fn write_cluster(&mut self, cluster_num: u32, data: &[u8]) -> Result<()> {
        self.validate_cluster_num(cluster_num)?;

        let bps = self.superblock.bytes_per_sector as u64;
        let spc = self.superblock.sectors_per_cluster as u32;

        let max_size = self.cluster_size();

        if data.len() > max_size {
            bail!("data length {} exceeds max size {max_size}", data.len());
        }

        let sector_num = self.data_area_sector_num() + (cluster_num - 2) * spc;

        self.validate_sector_num(sector_num)?;

        self.fp.seek(SeekFrom::Start(sector_num as u64 * bps))?;

        self.fp.write_all(data)?;

        self.fp.write_all(&vec![0; self.cluster_size() - data.len()])?;

        self.fp.flush()?;

        Ok(())
    }

    fn data_area_sector_num(&self) -> u32 {
        let sb = &self.superblock;

        sb.reserved_sectors as u32 + (sb.num_fat_copies as u32) * sb.sectors_per_fat
    }
}

#[derive(Debug, Eq, PartialEq)]
enum FatEntry {
    Free,
    Bad,
    Taken {
        next: u32
    },
    End
}

impl Fat32 {
    fn validate_fat_entry_num(&self, entry_num: u32) -> Result<()> {
        let sb = &self.superblock;

        let total_entries = sb.sectors_per_fat * sb.bytes_per_sector as u32 / 4;

        if entry_num >= total_entries {
            bail!("FAT entry {entry_num} is out of bounds (total: {total_entries})");
        }

        Ok(())
    }

    fn get_fat_entry(&mut self, entry_num: u32) -> Result<FatEntry> {
        self.validate_fat_entry_num(entry_num)?;

        let sb = &self.superblock;

        let start_byte = sb.reserved_sectors as u64 * sb.bytes_per_sector as u64;

        self.fp.seek(SeekFrom::Start(start_byte + entry_num as u64 * 4))?;

        let raw: u32 = self.fp.read_le()?;

        Ok(match raw {
            0 => FatEntry::Free,
            next  @ 0x2 ..= 0x0FFFFFEF => FatEntry::Taken { next },
            0x0FFFFFF7 => FatEntry::Bad,
            0x0FFFFFF8 ..= 0x0FFFFFFF => FatEntry::End,
            _ => bail!("unrecognised raw value: 0x{raw:x}")
        })
    }

    fn set_fat_entry(&mut self, num: u32, entry: FatEntry) -> Result<()> {
        self.validate_fat_entry_num(num)?;

        let sb = &self.superblock;

        let start_byte = sb.reserved_sectors as u64 * sb.bytes_per_sector as u64;

        let raw: u32 = match entry {
            FatEntry::Free => 0,
            FatEntry::Taken { next } => {
                if (0x2..=0x0FFFFFEF).contains(&next) {
                    next
                }
                else {
                    bail!("invalid FAT entry number for FatEntry::Taken: {next}")
                }
            },
            FatEntry::End => 0x0FFFFFFF,
            FatEntry::Bad => 0x0FFFFFF7
        };

        self.fp.seek(SeekFrom::Start(start_byte + num as u64 * 4))?;

        self.fp.write_le(&raw)?;

        let start_byte = (sb.reserved_sectors as u64 + sb.sectors_per_fat as u64) * sb.bytes_per_sector as u64;

        self.fp.seek(SeekFrom::Start(start_byte + num as u64 * 4))?;

        self.fp.write_le(&raw)?;

        self.fp.flush()?;

        Ok(())
    }

    fn get_first_free_cluster(&mut self) -> Result<u32> {
        let sb = &self.superblock;

        for i in 2 .. self.total_clusters() {
            if self.get_fat_entry(i)? == FatEntry::Free {
                return Ok(i);
            }
        }

        bail!("not enough space")
    }

    fn get_n_new_entries(&mut self, n: usize) -> Result<Vec<u32>> {
        let sb = &self.superblock;

        let mut new_clusters = vec![];

        for i in 2 .. self.total_clusters() {
            let entry = self.get_fat_entry(i)?;

            if entry == FatEntry::Free && new_clusters.len() < n {
                new_clusters.push(i);
            }
        }

        if new_clusters.len() < n {
            bail!("not enough space");
        }

        Ok(new_clusters)
    }

    fn read_raw_file(&mut self, start_cluster_num: u32, mut size: usize) -> Result<Vec<u8>> {
        if size == 0 {
            return Ok(vec![]);
        }

        self.validate_cluster_num(start_cluster_num)?;

        let mut cluster_num = start_cluster_num;

        let mut result = vec![];

        while size > 0 {
            let mut cluster = self.read_cluster(cluster_num)?;

            cluster.truncate(size);

            size = size.saturating_sub(cluster.len());

            result.extend(cluster);

            match self.get_fat_entry(cluster_num)? {
                FatEntry::Free => bail!("no data was found on disk (entry {cluster_num} was free)"),
                FatEntry::Bad => bail!("tried to access bad cluster {cluster_num}"),
                FatEntry::End => break,
                FatEntry::Taken { next } => {
                    cluster_num = next;
                }
            }
        }

        Ok(result)
    }

    fn save_raw_file(&mut self, start_cluster_num: u32, mut data: &[u8]) -> Result<()> {
        self.validate_cluster_num(start_cluster_num)?;

        let size = self.cluster_size();

        let clusters_needed = data.len().div_ceil(size);

        let mut clusters_allocated = vec![];

        let mut entry_num = start_cluster_num;

        loop {
            clusters_allocated.push(entry_num);

            let FatEntry::Taken { next } = self.get_fat_entry(entry_num)? else {
                break;
            };

            entry_num = next;
        }

        if clusters_needed > clusters_allocated.len() {
            let extra = clusters_needed - clusters_allocated.len() + 1;

            let new_entries = self.get_n_new_entries(extra)?;

            clusters_allocated.extend(new_entries);
        }
        else if clusters_needed < clusters_allocated.len() {
            let clusters_to_free = clusters_allocated.split_off(clusters_needed);

            for num in clusters_to_free {
                self.write_cluster(num, &[])?;

                self.set_fat_entry(num, FatEntry::Free)?;
            }
        }

        if data.is_empty() {
            return Ok(());
        }

        let allocated_chunks_iter = clusters_allocated
            .iter()
            .copied()
            .enumerate()
            .map(|(i, current)| (current, clusters_allocated.get(i + 1).copied()));

        let iter = data
            .chunks(size)
            .zip(allocated_chunks_iter);

        for (data, (cluster_num, next_cluster_num)) in iter {
            self.write_cluster(cluster_num, data)?;

            let entry = if let Some(next) = next_cluster_num {
                FatEntry::Taken { next }
            }
            else {
                FatEntry::End
            };

            self.set_fat_entry(cluster_num, entry)?;
        }

        Ok(())
    }
}

bitflags! {
    #[derive(Debug, Eq, PartialEq)]
    struct Attributes: u8 {
        const ReadOnly = 0x01;
        const Hidden = 0x02;
        const System = 0x04;
        const VolumeLabel = 0x08;
        const Directory = 0x10;
        const Archive = 0x20;
    }
}

const LONG_FILE_NAME: Attributes = Attributes::from_bits(0x0F).unwrap();

#[binrw]
#[brw(little)]
#[derive(Debug)]
struct ShortEntry {
    name_bytes: [u8; 8],
    ext_bytes: [u8; 3],
    attrs: u8,
    _reserved: u8,
    creation_time_hundredths: u8,
    creation_time: u16,
    creation_date: u16,
    last_access_date: u16,
    cluster_num_high_bytes: [u8; 2],
    write_time: u16,
    write_date: u16,
    cluster_num_low_bytes: [u8; 2],
    file_size: u32
}

impl ShortEntry {
    fn checksum(&self) -> u8 {
        let mut checksum = 0;

        let bytes = self
            .name_bytes
            .into_iter()
            .chain(self.ext_bytes);

        for byte in bytes {
            let x: u8 = if checksum & 1 == 1 {
                0x80
            }
            else {
                0
            };

            checksum = byte.wrapping_add(checksum >> 1).wrapping_add(x);
        };

        checksum
    }

    fn name(&self) -> String {
        let name = String::from_utf8_lossy(&self.name_bytes);
        let name = name.trim_ascii_end();

        let ext = String::from_utf8_lossy(&self.ext_bytes);
        let ext = ext.trim_ascii_end();

        if ext.is_empty() {
            name.to_string()
        }
        else {
            format!("{name}.{ext}")
        }
    }
}

#[binrw]
#[brw(little)]
#[derive(Debug)]
struct LongEntry {
    order: u8,
    name_first_part: [u8; 10],
    attrs: u8,
    _type: u8,
    checksum: u8,
    name_second_part: [u8; 12],
    _reserved: [u8; 2],
    name_last_part: [u8; 4]
}

impl LongEntry {
    fn name(&self) -> String {
        let mut name = String::from_utf16le_lossy(&[
            self.name_first_part.as_slice(),
            self.name_second_part.as_slice(),
            self.name_last_part.as_slice()
        ].concat());

        let end = name.find('\0').unwrap_or(name.len());

        name.truncate(end);

        name
    }
}

#[derive(Debug, Eq, PartialEq)]
enum DirEntryKind {
    File,
    Directory
}

#[derive(Debug, Eq, PartialEq)]
struct DirEntry {
    kind: DirEntryKind,
    display_name: String,
    name: String,
    start_cluster: u32,
    dir_start_cluster: u32,
    file_size: u32,
    attrs: Attributes,
    atime: NaiveDateTime,
    btime: NaiveDateTime,
    mtime: NaiveDateTime
}

fn ndt_now() -> NaiveDateTime {
    let time = Local::now();

    let date = NaiveDate::from_ymd_opt(
        time.year(),
        time.month(),
        time.day()
    ).expect("invalid date");

    let time = NaiveTime::from_hms_nano_opt(
        time.hour(),
        time.minute(),
        time.second(),
        time.nanosecond()
    ).expect("invalid time");

    NaiveDateTime::new(date, time)
}

fn ndt_to_fat32_repr(ndt: NaiveDateTime) -> (u16, u16, u8) {
    let date = {
        let epoch = "1980-1-1".parse().unwrap();

        let day = ndt.date().day() as u16;
        let month = ndt.date().month() as u16;

        let year = ndt
            .date()
            .years_since(epoch)
            .map(|v| v as u16)
            .expect("year is before epoch");

        day | (month << 5) | (year << 9)
    };

    let h = ndt.time().hour() as u16;
    let m = ndt.time().minute() as u16;
    let s = ndt.time().second() as u16;

    let ns = ndt.time().nanosecond();
    let hundredths = ns / 10_000_000;

    let time = (s / 2) | (m << 5) | (h << 11);

    let time_hundredths = (s as u8 % 2) * 100 + hundredths as u8;

    (date, time, time_hundredths)
}

fn fat32_repr_to_ndt(date: u16, time: u16, time_hundths: u8) -> NaiveDateTime {
    let day = date & 0b11111;
    let month = (date >> 5) & 0b1111;
    let year = 1980 + (date >> 9);

    let h = time >> 11;
    let m = time >> 5 & 0b11111;
    let ds = time & 0b11111;

    let s = ds + (time_hundths as u16 / 100);
    let ms = (time_hundths as u16 % 100) * 10;

    NaiveDate::from_ymd_opt(year as i32, month as u32, day as u32)
        .expect("invalid date")
        .and_hms_milli_opt(h as u32, m as u32, s as u32, ms as u32)
        .expect("invalid time")
}

fn random_name_and_ext() -> ([u8; 8], [u8; 3]) {
    let name_bytes = {
        let bytes = rand::random::<[u8; 4]>();

        let mut buf = [0; 8];

        hex::encode_to_slice(bytes, &mut buf);

        buf = buf.map(|b| b.to_ascii_uppercase());

        buf
    };

    let ext_bytes = {
        let bytes = rand::random::<[u8; 2]>();

        let mut buf = [0; 4];

        hex::encode_to_slice(bytes, &mut buf);

        buf = buf.map(|b| b.to_ascii_uppercase());

        buf[..3].try_into().unwrap()
    };

    (name_bytes, ext_bytes)
}

impl DirEntry {
    fn get_short_entry(&self, mut name_bytes: [u8; 8], mut ext_bytes: [u8; 3]) -> ShortEntry {
        if self.display_name == "." || self.display_name == ".." {
            name_bytes = [b' '; 8];
            ext_bytes = [b' '; 3];

            for (i, b) in self.name.bytes().enumerate() {
                name_bytes[i] = b;
            }
        }

        let [l1, l2, h1, h2] = self.start_cluster.to_le_bytes();

        let cluster_num_low_bytes = [l1, l2];
        let cluster_num_high_bytes = [h1, h2];

        let (creation_date, creation_time, creation_time_hundredths) = ndt_to_fat32_repr(self.btime);

        let (write_date, write_time, _) = ndt_to_fat32_repr(self.mtime);

        let (last_access_date, _, _) = ndt_to_fat32_repr(self.atime);

        ShortEntry {
            name_bytes,
            ext_bytes,
            attrs: self.attrs.bits(),
            _reserved: 0,
            cluster_num_low_bytes,
            cluster_num_high_bytes,
            file_size: self.file_size,
            creation_date,
            creation_time,
            creation_time_hundredths,
            write_date,
            write_time,
            last_access_date
        }
    }

    fn get_raw_bytes(&self, mut name_bytes: [u8; 8], mut ext_bytes: [u8; 3]) -> Vec<u8> {
        if self.display_name == "." || self.display_name == ".." {
            name_bytes = [b' '; 8];
            ext_bytes = [b' '; 3];

            for (i, b) in self.name.bytes().enumerate() {
                name_bytes[i] = b;
            }
        }

        let short = self.get_short_entry(name_bytes, ext_bytes);

        let needs_null_terminator = !self.display_name.len().is_multiple_of(26);

        let mut display_name = Cow::Borrowed(&self.display_name);

        if needs_null_terminator {
            let mut x = display_name.into_owned();

            x.push('\0');

            display_name = Cow::Owned(x);
        }

        let mut repr = Cursor::new(vec![]);

        if self.display_name != self.name {
            let mut chunked_display_name: Vec<Vec<u8>> = display_name
                .encode_utf16()
                .flat_map(u16::to_le_bytes)
                .chunks(26)
                .into_iter()
                .map(|chunk| chunk.collect())
                .collect();

            let mut chunks = chunked_display_name
                .iter_mut()
                .rev()
                .enumerate()
                .peekable();

            while let Some((i, bytes)) = chunks.next() {
                let order_flag = if chunks.peek().is_none() {
                    0x40
                }
                else {
                    0
                };

                if bytes.last() != Some(&0) {
                    bytes.push(0);
                }

                bytes.extend(std::iter::repeat_n(0xFF, 26 - bytes.len()));

                let entry = LongEntry {
                    order: i as u8 + 1 + order_flag,
                    name_first_part: bytes[..10].try_into().unwrap(),
                    name_second_part: bytes[10..22].try_into().unwrap(),
                    name_last_part: bytes[22..26].try_into().unwrap(),
                    attrs: LONG_FILE_NAME.bits(),
                    _reserved: [0; 2],
                    _type: 0,
                    checksum: short.checksum()
                };

                entry.write_le(&mut repr);
            }
        }

        short.write_le(&mut repr);

        repr.into_inner()
    }
}

impl Fat32 {
    fn read_directory_cluster(&mut self, mut cluster_num: u32) -> Result<Vec<DirEntry>> {
        let cluster = self.read_raw_file(cluster_num, usize::MAX)?;

        let raw_entries: Vec<&[u8]> = cluster
            .chunks_exact(32)
            .filter(|entry| entry[0] != 0xE5)
            .take_while(|entry| entry[0] != 0)
            .collect();

        let mut checksum_lookup: HashMap<u8, usize> = HashMap::new();

        let mut grouped_entries: Vec<(ShortEntry, Vec<LongEntry>)> = vec![];

        for entry_bytes in raw_entries.iter().rev() {
            let attrs = Attributes::from_bits(entry_bytes[11])
                .context("unexpected attributes")?;

            let reader = &mut Cursor::new(entry_bytes);

            if attrs.contains(LONG_FILE_NAME) {
                let mut entry = LongEntry::read(reader)?;

                entry.order &= 0x1f;

                let lfn_entries = checksum_lookup
                    .get(&entry.checksum)
                    .map(|&idx| &mut grouped_entries[idx].1)
                    .context("found LFN entry with no matching SFN")?;

                lfn_entries.push(entry);
            }
            else {
                let entry = ShortEntry::read(reader)?;

                checksum_lookup.insert(entry.checksum(), grouped_entries.len());

                grouped_entries.push((entry, vec![]));
            };
        }

        let mut dir_entries = vec![];

        for (short, mut longs) in grouped_entries {
            let name = short.name();

            longs.sort_by_key(|e| e.order);

            let mut display_name = longs
                .iter()
                .map(|e| e.name())
                .join("");

            if display_name.is_empty() {
                display_name.push_str(&name);
            }

            let attrs = Attributes::from_bits(short.attrs)
                .context("invalid attributes")?;

            let kind = if attrs.contains(Attributes::Directory) {
                DirEntryKind::Directory
            }
            else {
                DirEntryKind::File
            };

            let start_cluster = {
                let high = short.cluster_num_high_bytes;
                let low = short.cluster_num_low_bytes;

                let bytes = [low[0], low[1], high[0], high[1]];

                u32::from_le_bytes(bytes)
            };

            let atime = fat32_repr_to_ndt(
                short.last_access_date,
                0,
                0
            );

            let btime = fat32_repr_to_ndt(
                short.creation_date,
                short.creation_time,
                short.creation_time_hundredths
            );

            let mtime = fat32_repr_to_ndt(
                short.write_date,
                short.write_time,
                0
            );

            dir_entries.push(DirEntry {
                display_name,
                name,
                start_cluster,
                dir_start_cluster: cluster_num,
                file_size: short.file_size,
                kind,
                attrs,
                atime,
                btime,
                mtime
            });
        }

        Ok(dir_entries)
    }

    fn save_entry_data(&mut self, entry: &mut DirEntry, mut change_fn: impl FnMut(&mut DirEntry)) -> Result<()> {
        let mut dir_contents = self.read_directory_cluster(entry.dir_start_cluster)?;

        let same_entry = dir_contents
            .iter_mut()
            .find(|e| e.display_name == entry.display_name && e.kind == entry.kind)
            .expect("entry does not exist on disk");

        change_fn(entry);
        change_fn(same_entry);

        let mut dir_contents: Vec<&DirEntry> = dir_contents.iter().collect();

        self.overwrite_directory_entries(entry.dir_start_cluster, &dir_contents)?;

        Ok(())
}

fn read_file_from_entry(&mut self, entry: &mut DirEntry) -> Result<Vec<u8>> {
    if entry.kind != DirEntryKind::File {
        bail!("entry was not a file");
    }

    let data = self.read_raw_file(entry.start_cluster, entry.file_size as usize)?;

    self.save_entry_data(entry, |e| {
        e.atime = ndt_now();
    })?;

    Ok(data)
}

fn save_file_from_entry(&mut self, entry: &mut DirEntry, data: &[u8]) -> Result<()> {
    if entry.kind != DirEntryKind::File {
        bail!("entry was not a file");
    }

    self.save_raw_file(entry.start_cluster, data)?;

    self.save_entry_data(entry, |e| {
        e.mtime = ndt_now();
        e.file_size = data.len() as u32;
    })?;

    Ok(())
}

fn read_dir_from_entry(&mut self, entry: &mut DirEntry) -> Result<Vec<DirEntry>> {
    if entry.kind != DirEntryKind::Directory {
            bail!("entry was not a directory");
        }

    self.save_entry_data(entry, |e| {
        e.atime = ndt_now();
    })?;

        let mut entries = self.read_directory_cluster(entry.start_cluster)?;

        entries.retain(|e| e.display_name != "." && e.display_name != "..");

        Ok(entries)
    }

    fn read_root_dir(&mut self) -> Result<Vec<DirEntry>> {
        self.read_directory_cluster(self.superblock.root_dir_cluster_num)
    }

    fn get_entry_from_path(&mut self, path: impl AsRef<Path>) -> Result<DirEntry> {
        let path = path.as_ref();

        let mut parts = path
            .components()
            .peekable();

        let first_part = parts
            .next()
            .context("path was empty")?;

        if first_part != Component::RootDir {
            bail!("only absolute paths are supported");
        }

        let mut valid = self.read_root_dir()?;

        if parts.peek().is_none() {
            bail!("no DirEntry for root of file system");
        }

        'parts: while let Some(part) = parts.next() {
            for entry in valid {
                if entry.display_name.as_bytes() == part.as_os_str().as_encoded_bytes() {
                    dbg!(&entry);

                if parts.peek().is_none() {
                        return Ok(entry);
                    }

                    if entry.kind == DirEntryKind::Directory {
                        let mut cluster_num = entry.start_cluster;

                        if cluster_num == 0 {
                            cluster_num = self.superblock.root_dir_cluster_num;
                        }

                        valid = self.read_directory_cluster(cluster_num)?;

                        continue 'parts;
                    }

                    break; // we're on a file and can't go any further
                }
            }

            bail!("could not locate path: {}", path.display());
        }

        let mut entry = valid.remove(0);

        assert!(valid.is_empty(), "there should only be 1 valid result remaining in this list");

        self.save_entry_data(&mut entry, |e| {
            e.atime = ndt_now();
        })?;

        Ok(entry)
    }
 }

fn gen_unique_hashes(mut n: usize) -> Vec<([u8; 8], [u8; 3])> {
    let mut set = HashSet::new();

    while n > 0 {
        let value = random_name_and_ext();

        if set.contains(&value) {
            continue;
        }

        set.insert(value);

        n -= 1;
    }

    set.into_iter().collect()
}

impl Fat32 {
    fn overwrite_directory_entries(
        &mut self,
        mut dir_cluster_num: u32,
        entries: &[&DirEntry]
    ) -> Result<()> {
        let data: Vec<u8> = entries
            .iter()
            .zip(gen_unique_hashes(entries.len()))
            .flat_map(|(entry, (name, ext))| entry.get_raw_bytes(name, ext))
            .collect();

        if dir_cluster_num == 0 {
            dir_cluster_num = self.superblock.root_dir_cluster_num;
        }

        self.save_raw_file(dir_cluster_num, &data)?;

        if dir_cluster_num == self.superblock.root_dir_cluster_num && data.is_empty() {
            self.set_fat_entry(dir_cluster_num, FatEntry::End)?;
        }

        Ok(())
    }

    fn make_new_file(&mut self, parent: Option<&DirEntry>, name: &str) -> Result<DirEntry> {
        let parent_start_cluster = parent
            .map(|e| e.start_cluster)
            .unwrap_or(self.superblock.root_dir_cluster_num);

        let dir_contents = self.read_directory_cluster(parent_start_cluster)?;

        let mut dir_contents: Vec<&DirEntry> = dir_contents.iter().collect();

        let exists = dir_contents
            .iter()
            .find(|entry| entry.display_name == name)
            .is_some();

        if exists {
            bail!("entry with name {name:?} already exists");
        }

        let now = ndt_now();

        let start_cluster = self.get_first_free_cluster()?;

        self.set_fat_entry(start_cluster, FatEntry::End)?;

        let new_entry = DirEntry {
            name: String::new(),
            display_name: name.to_string(),
            kind: DirEntryKind::File,
            atime: now,
            btime: now,
            mtime: now,
            file_size: 0,
            attrs: Attributes::Archive,
            start_cluster,
            dir_start_cluster: parent_start_cluster
        };

        dir_contents.push(&new_entry);

        self.overwrite_directory_entries(parent_start_cluster, &dir_contents)?;

        Ok(new_entry)
    }

    fn make_single_dir(&mut self, parent: Option<&DirEntry>, name: &str) -> Result<DirEntry> {
        let (parent_start_cluster, real_parent_start_cluster) = match parent {
            Some(e) => (
                e.start_cluster,
                e.start_cluster
            ),
            None => (
                0,
                self.superblock.root_dir_cluster_num
            )
        };

        let dir_contents = self.read_directory_cluster(real_parent_start_cluster)?;

        let mut dir_contents: Vec<&DirEntry> = dir_contents.iter().collect();

        let exists = dir_contents
            .iter()
            .find(|entry| entry.display_name == name)
            .is_some();

        if exists {
            bail!("entry with name {name:?} already exists");
        }

        let (name_bytes, ext_bytes) = random_name_and_ext();

        let now = ndt_now();

        let start_cluster = self.get_first_free_cluster()?;

        self.set_fat_entry(start_cluster, FatEntry::End)?;

        let mut mandatory_directory_entries = [
            &DirEntry {
                name: ".".to_string(),
                display_name: ".".to_string(),
                kind: DirEntryKind::Directory,
                file_size: 0,
                attrs: Attributes::Directory,
                start_cluster,
                dir_start_cluster: start_cluster,
                atime: now,
                btime: now,
                mtime: now
            },
            &DirEntry {
                name: "..".to_string(),
                display_name: "..".to_string(),
                kind: DirEntryKind::Directory,
                file_size: 0,
                attrs: Attributes::Directory,
                start_cluster: parent_start_cluster,
                dir_start_cluster: start_cluster,
                atime: now,
                btime: now,
                mtime: now
            }
        ];

        self.overwrite_directory_entries(start_cluster, &mandatory_directory_entries)?;

        let new_entry = DirEntry {
            name: String::new(),
            display_name: name.to_string(),
            kind: DirEntryKind::Directory,
            atime: now,
            btime: now,
            mtime: now,
            file_size: 0,
            attrs: Attributes::Directory,
            start_cluster,
            dir_start_cluster: real_parent_start_cluster
        };

        dir_contents.push(&new_entry);

        self.overwrite_directory_entries(real_parent_start_cluster, &dir_contents)?;

        Ok(new_entry)
    }

    fn make_new_dir(&mut self, path: impl AsRef<Path>) -> Result<DirEntry> {
        let path = path.as_ref();

        let mut parts = path
            .components()
            .peekable();

        let first_part = parts
            .next()
            .context("path was empty")?;

        if first_part != Component::RootDir {
            bail!("only absolute paths are supported");
        }

        if parts.peek().is_none() {
            bail!("root directory already exists");
        }

        let any_invalid_components = path
            .components()
            .any(|c| c == Component::CurDir || c == Component::ParentDir);

        if any_invalid_components {
            bail!("only absolute paths are supported");
        }

        let mut current_dir = None;
        let mut valid_next = self.read_root_dir()?;

        'parts: while let Some(part) = parts.peek() {
        for mut entry in valid_next {
                if entry.display_name.as_bytes() != part.as_os_str().as_encoded_bytes() {
                    continue;
                }

                parts.next();

                if parts.peek().is_none() {
                    bail!("directory {path:?} already exists");
                }

                if entry.kind == DirEntryKind::Directory {
                    valid_next = self.read_dir_from_entry(&mut entry)?;

                    current_dir = Some(entry);

                    continue 'parts;
                }

                bail!("cannot make a new directory inside a file");
            }

            break;
        }

        for comp in parts {
            let Component::Normal(name) = comp else {
                bail!("invalid component found: {comp:?}");
            };

            let name = name
                .to_str()
                .context("only Unicode strings are allowed")?;

            let new_dir = self.make_single_dir(current_dir.as_ref(), name)?;

            current_dir = Some(new_dir);
        }

        Ok(current_dir.expect("this should not be None"))
    }
}

impl Fat32 {
    fn delete_entry(&mut self, mut entry: DirEntry) -> Result<()> {
        let mut dir_contents = self.read_directory_cluster(entry.dir_start_cluster)?;

        let entry_idx = dir_contents
            .iter_mut()
            .position(|e| e.display_name == entry.display_name && e.kind == entry.kind)
            .expect("entry does not exist on disk");

        dir_contents.swap_remove(entry_idx);

        let mut dir_contents: Vec<&DirEntry> = dir_contents.iter().collect();

        self.overwrite_directory_entries(entry.dir_start_cluster, &dir_contents)?;

        self.save_raw_file(entry.start_cluster, &[])?;

        self.set_fat_entry(entry.start_cluster, FatEntry::Free)?;

        Ok(())
    }

    fn delete_file_from_entry(&mut self, entry: DirEntry) -> Result<()> {
        if entry.kind != DirEntryKind::File {
            bail!("entry was not a file");
        }

        self.delete_entry(entry)
    }

    fn delete_dir_from_entry(&mut self, mut entry: DirEntry) -> Result<()> {
        if entry.kind != DirEntryKind::Directory {
            bail!("entry was not a directory");
        }

    for child_entry in self.read_dir_from_entry(&mut entry)? {
            match child_entry.kind {
                DirEntryKind::File => {
                    self.delete_file_from_entry(child_entry)?;
                },
                DirEntryKind::Directory => {
                    self.delete_dir_from_entry(child_entry)?;
                }
            }
        }

        self.delete_entry(entry)?;

        Ok(())
    }
}

fn main() -> Result<()> {
    let fp = OpenOptions::new()
        .read(true)
        .write(true)
        .open("fat32.img")?;

    let mut fat32 = Fat32::new(fp)?;

    fat32.make_new_dir("/a/b/c/d")?;

    let dir = fat32.get_entry_from_path("/a")?;

    fat32.delete_dir_from_entry(dir)?;

    println!("root dir: {:#?}", fat32.read_root_dir()?);

    println!("all done!");

    Ok(())
}
