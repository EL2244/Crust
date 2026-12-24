#!/bin/sh
# Writes check.out, search.out, lean_vector.out and prove.out. Times are for one core.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
cargo build -q --release
B=${CARGO_TARGET_DIR:-target}/release/routed
"$B" check > check.out
for l in routed plain; do echo $l; "$B" search $l; done > search.out
p() { echo "$*"; "$B" prove "$@"; }
python3 lean_vector.py > lean_vector.out
{ p routed 12,50,2,1,8,0,697,6,12,54,18,4,11,35,18; p routed 12,50,2,1,8,0,697,6,13,46,18,4,12,31,18
  p plain 13,49,1,1,8,0,178,6,13,54,18,4,12,35,18,3,11,28,18; p plain 13,49,1,1,8,0,178,6,15,40,18,4,14,28,18,3,13,23,18; } > prove.out
