#!/bin/sh
# The authorization circuit in two leaf shapes.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
for s in 11,49,1,1,8,0,512,6,12,48,18,4,12,28,19 10,49,1,1,8,0,224,6,13,35,18,4,12,25,18; do cargo run -q --release --manifest-path spend/Cargo.toml -- $s || exit 1; done
