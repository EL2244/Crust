#!/bin/sh
# Counts the cell's hash calls under each signature, and measures the peak memory of a process that sets up and proves cells; prints slot.out.
cd "$(dirname "$0")/../../shared/cell-prototype" || exit 1
export RAYON_NUM_THREADS=1 RUSTFLAGS="-C target-cpu=native"
A=10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1
B=10,50,1,1,8,1,232,6,12,41,20,4,12,16,14/50,387,3@2
cargo build -q --release --bin bench_cell 2> /dev/null || exit 1
P=${CARGO_TARGET_DIR:-target}/release/bench_cell
for rows in ap ap23 line; do for large in 0 1; do
  o=$("$P" $rows $A $large 0) || exit 1; printf '%s\n' "$o" | sed 's/ Count { hash: / calls /; s/,.*//'
done; done
peak() { python3 -c 'import resource, subprocess, sys
subprocess.run(sys.argv[2:], stdout=subprocess.DEVNULL, check=True)
print("peak memory, MB:", round(resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss * 1024 / 1e6), "at depth", sys.argv[1])' "$@"; }
peak 48 "$P" ap $A 0 1 || exit 1
peak 57 "$P" ap $B 1 1
