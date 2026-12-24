#!/bin/sh
# run.sh fit | counts | times | shapes | test: builds the crate and runs one program. Times are for one core, with an allocator that keeps freed memory.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native"
case "$1" in
  shapes) python3 shapes.py ;;
  test) cargo test --release ;;
  times) cargo build --release -q && grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //' &&
    for pass in 1 2 3 4 5; do for s in base control skew; do RAYON_NUM_THREADS=1 MALLOC_ARENA_MAX=1 MALLOC_MMAP_MAX_=0 MALLOC_TRIM_THRESHOLD_=17179869184 "${CARGO_TARGET_DIR:-target}/release/times" $s 4 2>&1; done; done | python3 times.py ;;
  *) cargo run --release -q --bin "$1" ;;
esac
