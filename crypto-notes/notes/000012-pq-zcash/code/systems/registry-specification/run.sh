#!/bin/sh
# Rewrites the saved outputs: all of them, or one group of counts, tests, simulate, leaf, block and tile.
# The counts take two minutes, and the rest about 40 minutes.
set -e
group=$1
case $group in ""|counts|tests|simulate|leaf|block|tile) ;; *) echo "usage: sh run.sh [counts|tests|simulate|leaf|block|tile]" >&2; exit 2;; esac
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
cargo build --release
B=${CARGO_TARGET_DIR:-target}/release
log=$(mktemp)
trap 'rm -f "$log"' EXIT
want() { [ -z "$group" ] || [ "$group" = "$1" ]; }
if want tests; then
  cargo test --release > "$log" 2>&1 || { tail -40 "$log" >&2; exit 1; }
  grep -E '^test [a-z0-9_:]+ [.]{3} ' "$log" | LC_ALL=C sort > tests.out
fi
if want simulate; then
  "$B/simulate" > "$log"
  tail -4 "$log" | sed -E 's/, re-sync.*//; s/; total.*//' > simulate.out
fi
# One core, and an allocator that keeps freed memory, as a long-running prover would.
export RAYON_NUM_THREADS=1 MALLOC_ARENA_MAX=1 MALLOC_MMAP_MAX_=0 MALLOC_TRIM_THRESHOLD_=17179869184
run() { echo "\$ $*"; env PATH="$B:$PATH" "$@"; }
machine() { grep -m1 'model name' /proc/cpuinfo | sed 's/.*: /one core of /'; }
C1151=11,50,1,1,8,0,304,6,12,44,18,4,13,24,20@4
C1247=11,50,1,1,8,0,328,6,12,45,17,4,13,25,17@5
C1471=11,50,1,1,8,0,384,6,12,46,19,4,13,25,19@7
C1983=11,50,1,1,8,0,512,6,13,42,19,4,13,26,19@8
C2303=12,50,1,1,8,0,592,6,13,43,20,4,13,27,17@10
if want leaf; then {
  machine
  for s in S L; do
    run leaf_bench $s 2 2; run leaf_bench $s 2 32; run leaf_bench $s 4 4; run leaf_bench $s 8 8
    run leaf_bench $s 2 2 $C1983
    run PLAIN=1 leaf_bench $s 2 2 $C2303
    run PLAIN=1 ONE=1 leaf_bench $s 2 2 $C1471
  done
  run ONE=1 leaf_bench S 2 2 $C1151; run ONE=1 leaf_bench L 2 2 $C1247
} > leaf_bench.out; fi
if want block; then {
  machine
  run block_bench S 128 all; run block_bench L 128 all; run THIRD=1 block_bench S 128 all
  for s in S L; do run block_bench $s 128 one; run PLAIN=1 SHAPE=$C2303 block_bench $s 128 one; done
  run ONE=1 SHAPE=$C1151 block_bench S 128 one
} > block_bench.out; fi
if want tile; then {
  machine
  run tile_bench tile 16000000; run tile_bench window 4000000; run tile_bench cert 81
} > tile_bench.out; fi
if want counts; then
  "$B/auth_counts" > auth_counts.out
  "$B/leaf_counts" > leaf_counts.out
  python3 sizes.py > sizes.out
  python3 one_reading.py > one_reading.out
  python3 certificates.py > certificates.out
  python3 certificates.py --lean > ../../../lean/systems/registry-specification/ShapeCertificates.lean
fi
