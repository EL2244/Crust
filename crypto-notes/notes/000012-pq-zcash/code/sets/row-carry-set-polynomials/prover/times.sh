#!/bin/sh
# Single-core times in milliseconds at child rates 2^-6, 2^-5, 2^-4, on a warm heap. BIN names a directory of built programs.
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 MALLOC_MMAP_MAX_=0 MALLOC_TRIM_THRESHOLD_=8000000000
[ -n "$BIN" ] || { cd "$(dirname "$0")" && cargo build --release -q || exit 1; BIN=target/release; }
grep -m1 "model name" /proc/cpuinfo | sed 's/.*: /processor: /'
for b in 6 5 4; do "$BIN/carry_costs" time $b 128 0 || exit 1; done
