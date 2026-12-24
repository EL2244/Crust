#!/bin/sh
set -e; cd "$(dirname "$0")"
cc -O3 -march=native -o test test.c -lgmp -lm
for s in 1 2 3; do ./test $s; done > test.out
for s in 1 2 3; do ./test $s time; done > time.out
for p in bounds sizes costs search; do python3 $p.py > $p.out; done
