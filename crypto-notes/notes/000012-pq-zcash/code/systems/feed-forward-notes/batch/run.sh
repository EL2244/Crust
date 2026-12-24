#!/bin/sh
# Writes tests.out, sizes.out and batch_times.out. The seeded runs sign on eight threads.
set -e
cd "$(dirname "$0")"
RUSTFLAGS="-C target-cpu=native" cargo build --release
batch=${CARGO_TARGET_DIR:-target}/release/batch
"$batch" > tests.out
{
    sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1 >&2
    RAYON_NUM_THREADS=1 "$batch" 26 unsigned clear:10:1 clear:10:2 clear:8:1 clear:6:1 \
        compressed:10:1 compressed:10:2 compressed:8:1 compressed:6:1 either:10:1
    RAYON_NUM_THREADS=8 "$batch" 26 seeded clear:10:2 compressed:10:2 either:10:2
    RAYON_NUM_THREADS=1 "$batch" 32 unsigned clear:10:1 clear:10:2 clear:8:1 clear:6:1
    RAYON_NUM_THREADS=1 "$batch" 32 unsigned compressed:10:1 compressed:10:2 compressed:8:1 compressed:6:1
    RAYON_NUM_THREADS=8 "$batch" 32 seeded clear:10:2 compressed:10:2
} > sizes.out 2> batch_times.out
