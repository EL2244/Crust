#!/bin/sh
# Times, sizes and memory on one core: a wallet proof, and block proofs for 16, 64 and 128 of them (shapes from seal_shape.py).
export RAYON_NUM_THREADS=1
cargo build -q --release
run() { p=$1; shift; cargo run -q --release --bin "$p" -- "$@" 2>&1 | grep -E '^(n |k |time:)'; }
LEAF=11,50,1,1,6,12,50,0,4,12,30,0; GRIND=20,0,0,0,0,0,0,20,0,20
grep -m1 'model name' /proc/cpuinfo
run single $LEAF $GRIND
run aggregate $LEAF $GRIND 15,50,1,0,6,13,88,20,4,13,41,20,4,12,28,20 16
run aggregate $LEAF $GRIND 17,50,1,0,6,15,88,20,4,15,41,20,4,14,28,20,3,11,28,20 64
run aggregate $LEAF $GRIND 18,50,1,0,6,16,88,20,4,16,41,20,4,15,28,20,4,11,28,20 128
