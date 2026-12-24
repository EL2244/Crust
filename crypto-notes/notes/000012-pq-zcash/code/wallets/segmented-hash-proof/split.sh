#!/bin/sh
# Circuit, verifier, traffic and merge counts on the listed shapes, then the soundness and view tests. Times go to standard error.
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1
cargo build -q --release --manifest-path split/Cargo.toml || exit 1
r() { cargo run -q --release --manifest-path split/Cargo.toml -- "$@"; }
grep -m1 'model name' /proc/cpuinfo >&2
A=10,25,1,1,8,0,484,5,12,49,17,4,13,26,18
B=10,25,1,1,8,0,506,5,12,49,19,4,13,26,19
r S 2 2 $A
r L 2 2 $B
r S 2 32 $A
r L 2 32 $B
r S 4 32 11,25,1,1,8,0,616,5,13,44,18,4,13,27,18
r L 4 32 11,25,1,1,8,0,324,5,13,44,20,5,13,24,22
r S 8 32 11,25,1,1,8,0,424,5,15,35,21,5,13,25,21
r L 8 32 11,25,1,1,8,0,472,5,15,36,19,5,13,26,18
r S 2 2 $A 11,50,1,1,8,0,484,6,12,49,17,4,13,26,18 15,52,1,0,0,0,392,6,12,107,19,4,12,46,20,4,12,28,18 12,52,1,0,0,0,400,6,14,39,19,5,13,24,21
[ "$1" = times ] || r S 2 2 $A test
