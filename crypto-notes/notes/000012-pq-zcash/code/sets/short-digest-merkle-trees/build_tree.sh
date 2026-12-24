#!/bin/sh
# Times build_tree on the three parameter sets of params.out with budget 2^32.
set -e
cd "$(dirname "$0")"
clang -O3 -march=native -o build_tree build_tree.c -lm
lscpu | sed -n 's/^Model name: *//p'
for w in 18.0 20.0 24.6; do
    set -- $(grep "^W $w S n0,h,q" params.out)
    echo "witness bits 2^$w: n0 $5, h $6, q $7, w $9"
    out=$(./build_tree $5 $6 $7 $9 400 "$(grep -A4 "^W $w S n0,h,q" params.out | tail -1)") || bad=1
    printf '%s\n' "$out" | grep -v -e '^cap' -e '^first'
done
exit ${bad:-0}
