#!/bin/sh
# Times the proofs of absence and insertion, and the validator's handling of nullifiers, on one core; prints pruning.out.
cd "$(dirname "$0")/../../shared/cell-prototype" || exit 1
export RAYON_NUM_THREADS=1 RUSTFLAGS="-C target-cpu=native"
cargo build -q --release --bin bench_nodes --bin bench_native 2> /dev/null || exit 1
grep -m1 'model name' /proc/cpuinfo
B=${CARGO_TARGET_DIR:-target}/release
"$B/bench_nodes" ap 10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1 7 || exit 1
o=$("$B/bench_native" 1930000) || exit 1; printf '%s\n' "$o" | grep '^validator'
