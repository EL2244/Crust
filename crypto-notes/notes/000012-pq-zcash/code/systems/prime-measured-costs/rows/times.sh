#!/bin/sh
# usage: times.sh DIR [RUN..]   Proves every step of the named runs (all if none) on one core, and writes their logs to DIR. times.py sums them up.
# About 50 minutes in all; wide and big take most. For a core without GFNI, set RUSTFLAGS="-C target-cpu=skylake-avx512".
cd "$(dirname "$0")"
cargo build -q --release || exit 1
B=${CARGO_TARGET_DIR:-target}/release/prime-rows; D=$1; shift; mkdir -p $D
[ -f $D/files/lines.txt ] || $B files $D/files > /dev/null
for r in ${*:-fresh shapes pay serve cold fifteen mid big wide}; do
  case $r in
    fresh) e="PAY=1 UNFOLD=1 MATRICES=";; shapes) e=SHAPES=1;; pay) e="PAY=1 UNFOLD=1";; serve) e="PAY=1 SERVE=1";; cold) e="SEAM=0 COLD=1027";;
    fifteen) e="BIG=15 SMALL=1 ONLY=1";; mid) e="BIG=511 CELL=1 ONLY=1";; big) e="BIG=4095 CELL=1 ONLY=1";; wide) e=WT=910;;
  esac
  env PROVE=1 MATRICES=$D/files $e $B chain > $D/$r.log || exit 1
done
