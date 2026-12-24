#!/bin/sh
# Sizes and single-core times of Section 5; prints bench.out. Six runs of each tree, about half an hour and 5 GB of memory. PIN is an optional command that pins the timed runs to a core.
set -e; cd "$(dirname "$0")"; export RUSTFLAGS="-C target-cpu=native"
cargo build -q --release
B=${CARGO_TARGET_DIR:-target}/release/bench
grep -m1 'model name' /proc/cpuinfo
for a in "wide 512" "narrow32 256" "narrow16 128" "narrow64 64"; do REPS=0 $B $a > /dev/null; for i in 1 2 3 4 5 6; do echo "== $a"; REPS=${REPS:-5} $PIN $B $a; done; done
