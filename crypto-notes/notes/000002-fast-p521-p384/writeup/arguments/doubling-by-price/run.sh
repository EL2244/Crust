#!/bin/sh
# usage: sh run.sh   writes out/; needs OR-Tools
. "$(dirname "$0")/../../keep.sh"
t() { echo "\$ price.py $*"; python3 price.py "$@" | grep -o -E "OPTIMAL|FEASIBLE|price [0-9.]+ M [0-9.]+ S [0-9.]+" | tr '\n' ' '; echo; }
prices() {
  for s in 60 80 100; do for R in 0 30 60; do t 2 gen 60 s=$s R=$R short; done; done
  for s in 60 80; do for R in 0 30; do t 2 gen 60 s=$s R=$R p=50 short; done; done
  for l in 4 6 8 10 15 20 30; do t 2 gen 60 s=80 R=30 l=$l r=$l short; done
  for s in 30 35 45 55; do t 2 sq 60 s=$s am3 short; done
}
keep price.txt prices
