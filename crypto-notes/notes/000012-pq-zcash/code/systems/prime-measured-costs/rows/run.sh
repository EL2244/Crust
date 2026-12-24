#!/bin/sh
# Builds the crate, runs its tests, and writes files.out, steps.out and refused.out. No proofs are made; times.sh makes them.
# COLD=1027: a note left unspent for ten years (4,096 blocks of 75 s an epoch).
cd "$(dirname "$0")"
export LC_ALL=C
cargo build --release && cargo test --release || exit 1
B=${CARGO_TARGET_DIR:-target}/release/prime-rows
D=$(mktemp -d) || exit; $B files $D > files.out; rm -r "$D"
python3 -B ../../../short-proofs/self-verifying-proof-coding/rounds.py cube 15,56,1,0,0,1,291,6,12,124,18,4,10,84,16,4,9,54,14 >> files.out  # the shape of ga
for e in SIZES=1 SHAPES=1 "PAY=1 UNFOLD=1" "PAY=1 SERVE=1" "SEAM=0 COLD=1027" "WT=910 LONGL=1" WAL=1 "BIG=15 SMALL=1 ONLY=1" "BIG=511 CELL=1 ONLY=1" "BIG=4095 CELL=1 ONLY=1" "BIG=40 SPEND=20 OUT=15 GRP=3 ONLY=1"; do echo "## $e"; env $e $B chain; done > steps.out
(echo "## edge"; $B edge) >> steps.out
(NEG=1 SHAPES=1 BIG=40 ALLGA=1 LONG=1 CELL=1 $B chain; NEG=1 BIG=6 SPEND=2 OUT=4 GRP=2 ONLY=1 $B chain | grep ^rows | sed 's/.*; edits/rows of several signers; edits/'; NEG=1 FORGE=1 $B chain) | grep -E '^refused|^forged|^rows|selector' | LC_ALL=C sort | uniq -c > refused.out
