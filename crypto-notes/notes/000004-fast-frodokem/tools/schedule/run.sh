#!/bin/bash
# run.sh [SECONDS [OPTION...] [ROUTINE...]] > raw/CPU.txt: runs search.py, SECONDS for each routine, then times the
# operations of bench/kernels with the crate's routines and with those found, the least of five runs each.
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p out
[[ "$*" == *--refine* ]] || rm -rf out/found
./search.py --seconds "${1:-1200}" out/found "${@:2}" | tee out/log
arch=$(uname -m) flags=
[ "$arch" = x86_64 ] || flags=-march=armv8.2-a+crypto+dotprod
cc -O2 ../../bench/solo.c -o out/solo -ldl
for side in crate:../../code/src found:out/found; do
  cc -O2 $flags -fPIC -shared -Wa,--noexecstack ../../bench/kernels/kernels.c \
    "${side#*:}"/{keccak,frodo}/asm/"$arch"/*.s -o "out/${side%:*}.so"
done
names=$(awk '!/^#/ { sub("sha3_", "", $1); print "^" $1 }' out/log | sort -u | paste -sd '|')
for op in $(out/solo out/crate.so | grep -E "$names|^shake_rows4_vl"); do
  for _ in 1 2 3 4 5; do
    core=$(python3 ../../bench/quiet.py)
    for side in crate found; do taskset -c "$core" out/solo "out/$side.so" "$op"; done
  done | awk '!($2 in t) || $9 < t[$2] { t[$2] = $9 }
    END { printf "whole %s crate %.1f found %.3f\n", $3, t["crate"], t["found"] / t["crate"] }'
done
