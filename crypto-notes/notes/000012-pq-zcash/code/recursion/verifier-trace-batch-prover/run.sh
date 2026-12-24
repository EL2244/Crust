#!/bin/sh
# Rewrites the saved outputs. T is a command that pins a run to one core, such as "taskset -c 2". Each timing is the median of five passes.
set -e; cd "$(dirname "$0")"; export GLIBC_TUNABLES=glibc.malloc.hugetlb=1 RUSTFLAGS="-C target-cpu=native" CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-$PWD/target}"
for s in certificates shape_148 baseline_shapes; do python3 -B $s.py > $s.out; done
(cd prover && cargo test --release && cd ../witness && cargo test --release) 2>&1 | grep '^test .* \.\.\. ' | sort > tests.out
[ $(grep -c ' ok$' tests.out) = $(cat */tests/*.rs | grep -c '^#.test') ]
(cd prover && cargo build --release); (cd witness && cargo build --release)
B=$CARGO_TARGET_DIR/release; export RAYON_NUM_THREADS=1
"$B/counts" > counts.out
P=$CARGO_TARGET_DIR/passes   # a file, since a pipe would hide a pass that fails
for i in 1 2 3 4 5; do for b in small:14:3 small:56:2 small:112:1 small:112:4 large:88:1 large148:72:6; do $T "$B/wide" 9 $b; done; done > "$P"; python3 median.py < "$P" > wide.out
for i in 1 2 3 4 5; do $T "$B/witness"; done > "$P"; python3 median.py < "$P" > witness.out
for i in 1 2 3 4 5; do for r in small14 small56 large44 large148-36 four two; do $T "$B/baseline" $r; done; done > "$P"; python3 median.py < "$P" > baseline.out
python3 -B tree.py > tree.out
