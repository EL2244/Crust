#!/bin/sh
# Sizes and CPU times at 2^26 records, 2^15 points and 26 grinding bits.
set -e
cd "$(dirname "$0")"
cargo build --release
: > sizes.out
{ grep -m1 'model name' /proc/cpuinfo; echo "threads: ${RAYON_NUM_THREADS:-$(nproc)}; medians of three batches"; } > bench_times.out
run() {
    title=$1
    shift
    echo "== $title" >> sizes.out
    echo "== $title" >> bench_times.out
    env "$@" >> sizes.out 2>> bench_times.out
}
run "Johnson radius" target/release/gray-pool 26 15 26 0 6 8 10
run "unique decoding" UNIQUE=1 target/release/gray-pool 26 15 26 6 8 10
run "Johnson radius, with the device's proof" DEV=1 target/release/gray-pool 26 15 26 0 6 10
