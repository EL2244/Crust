#!/bin/sh
# Medians of 9 runs on one thread, then the tree generator alone (best of 9) for binary trees and for arity 8.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
cargo build -q --release || exit 1
grep -m1 'model name' /proc/cpuinfo
o=$(target/release/run 1:2:1:0:20:12,51,1,1,9,0,480,6,12,56,19,5,12,28,18 2>/dev/null) || exit 1
echo "$o" | sed -n -E -e 's/; Count.*//' -e '/^tape| ms$|^mean object/p'
for lg in 1 3; do gcc -O3 -march=native -DLG=$lg -o target/generator ../generator.c || exit 1; o=$(target/generator) || exit 1; echo "generator.c, arity $((1<<lg)): $(echo "$o" | tail -1)"; done
