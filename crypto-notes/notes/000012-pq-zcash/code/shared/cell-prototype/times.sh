#!/bin/sh
# Times of proving, merging and validating on one core, three runs each; prints times.out.
cd "$(dirname "$0")" || exit 1
export RAYON_NUM_THREADS=1 RUSTFLAGS="-C target-cpu=native"
A=10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1
grep -m1 'model name' /proc/cpuinfo
cargo build -q --release --bin bench_cell 2> /dev/null || exit 1
for n in 1 512; do
  for i in 1 2 3; do echo "== $n cells, run $i"; o=$("${CARGO_TARGET_DIR:-target}/release/bench_cell" ap $A 0 $n) || exit 1; printf '%s\n' "$o" | grep -v '^id '; done
done
