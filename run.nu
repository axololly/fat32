sudo mkfs.fat -F 32 -S 512 fat32.img
cargo run
sudo umount test
sudo mount fat32.img test
