#!/bin/sh
# run.sh test > test.out; run.sh prove > prove.out (one core)
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
[ "$1" = prove ] && grep -m1 'model name' /proc/cpuinfo
cargo run -q --release "$1"
