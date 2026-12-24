#!/bin/sh
# Usage: prototype.sh costs | prove
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
run() { cargo run -q --release --manifest-path prototype/Cargo.toml --bin "$@"; }
case $1 in
costs) run costs;;
prove) for s in 11,49,1,1,8,0,512,6,12,48,18,4,12,28,19 10,49,1,1,8,0,224,6,13,35,18,4,12,25,18; do run prove -- $s || exit 1; done;;
*) echo "usage: prototype.sh costs | prove" >&2; exit 2;;
esac
