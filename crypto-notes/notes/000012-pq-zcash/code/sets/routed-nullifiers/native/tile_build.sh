#!/bin/sh
# tile_build.sh > tile_build.out
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native"
grep -m1 'model name' /proc/cpuinfo
cargo run -q --release --bin tile_build 26 && cargo run -q --release --bin tile_build 26 256
