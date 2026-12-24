#!/bin/sh
# Single-core times, on a warm heap. BIN names a directory of built programs.
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 MALLOC_MMAP_MAX_=0 MALLOC_TRIM_THRESHOLD_=30000000000
[ -n "$BIN" ] || { cargo build --release -q; BIN=target/release; }
PHASES=1 $BIN/rates > rates.out 2>&1
