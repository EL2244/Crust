#!/bin/sh
# Known-answer tests, attacks, bytes and Keccak calls per party, and the sizes given by formula.
# "sh run.sh times" prints timings.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
run() { cargo run --release -q -- "$@"; }
if [ "$1" = times ]; then run times S16,S32,T16,X8 s 2,8,16 256; exit; fi
run kat > kat.out
for set in T16 X8; do run attacks $set; done > attacks.out
run sizes S16,S32,T16,X8 s 2,8,16 32 > sizes.out
python3 counts.py > counts.out
python3 swoosh.py > swoosh.out
python3 bounds.py > bounds.out
