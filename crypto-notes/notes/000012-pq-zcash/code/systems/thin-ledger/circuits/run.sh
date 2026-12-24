#!/bin/sh
# Rewrites the saved outputs. "sh run.sh counts" skips the timings, which take about ten minutes on one core.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
cargo build --release
B=${CARGO_TARGET_DIR:-target}/release
"$B/counts" > counts.out
log=$(cargo test --release -- --nocapture --test-threads=1)
echo "$log" | grep -o -E '[a-z.]+: refused.*|[0-9]+ altered.*|result: ok. [1-9][0-9]* passed; 0 failed' > tests.out
[ "$1" = counts ] && exit
# One core, and an allocator that keeps freed memory, as a long-running prover would.
export RAYON_NUM_THREADS=1 MALLOC_ARENA_MAX=1 MALLOC_MMAP_MAX_=0 MALLOC_TRIM_THRESHOLD_=17179869184
{ grep -m1 'model name' /proc/cpuinfo | sed 's/.*: /one core of /'; "$B/bench"; "$B/tower"; } > bench_times.out
