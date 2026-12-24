#!/bin/bash
# builds the crate and writes count.out, merge.out, tamper.out and rank.out
set -e
cd "$(dirname "$0")"
RUSTFLAGS="-C target-cpu=native" cargo build --release
T=${CARGO_TARGET_DIR:-target}/release
for a in "140,26,20,16,110,564,OT,13 1 0" "172,22,18,13,110,523,OTT,9 1 0" "252,23,33,17,150,1604,OT,12 1 830" \
  "236,22,36,15,177,1475,OO,19 2 0" "268,24,27,12,198,1353,OTTT,5 2 0" "252,24,39,15,212,1891,OO,19 2 300"; do "$T/count" $a 0; done > count.out
"$T/count" 236,22,36,15,177,1475,OO,19 2 0 0 m >> count.out
"$T/merge" 236,22,36,15,177,1475,OO,19 1 t > merge.out
"$T/tamper" 236,22,36,15,177,1475,OO,19 2 > tamper.out
"$T/rank" 220,24,17,13,116,620,OTT,10 1 1 > rank.out
