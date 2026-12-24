#!/bin/sh
# Times of the fold lookup on one core: the wallet's fold, one evaluation of the table, and hashing the table.
grep -m1 'model name' /proc/cpuinfo
g++ -O3 -march=native -o field_bench field_bench.cpp && ./field_bench && rm field_bench
RUSTFLAGS="-C target-cpu=native" cargo run -q --release --manifest-path fold-lookup/Cargo.toml bench
