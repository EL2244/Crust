#!/bin/sh
# The pinned form of Section 5, on one core; prints pinned.out. It runs the cell prototype's prover in the keyed-data mode,
# on stand-in wallet proofs with the shape of variant F for 2,199 calls.
set -e; cd "$(dirname "$0")/../../shared/cell-prototype"
export RAYON_NUM_THREADS=1 RUSTFLAGS="-C target-cpu=native --cfg keyed" CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target/keyed}
WALLET=12,49,1,1,8,0,288,6,13,43,20,5,12,16,20/58,503,4
WIDE=17,106,1,0,0,0,640,7,10,282,17,4,9,100,16,4,8,34,17/60,831,5@3
DOWN=13,106,1,0,0,0,512,7,11,72,18,5,10,23,18/70,751,4@4
WRAP=12,52,1,0,0,0,336,6,13,44,21,5,13,15,21/70,708,4@5
FINAL=11,52,1,0,0,2,336,6,15,30,20,4,12,16,21/66,535,4@6
grep -m1 'model name' /proc/cpuinfo
cargo run -q --release --bin bits $WALLET@1 $WIDE $DOWN $WRAP $FINAL
LEAVES=512,512,512,512 REPS=5 cargo run -q --release --bin bench_stamp $WALLET@1 $WALLET@2 $WRAP $FINAL $WIDE:64:64:8:$DOWN
