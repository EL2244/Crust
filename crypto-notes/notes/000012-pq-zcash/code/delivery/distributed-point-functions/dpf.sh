#!/bin/sh
# sizes and times on one core, three runs of each.  PIN='taskset -c 2' sh dpf.sh
cd "$(dirname "$0")" || exit
cc -O3 -march=native -o dpf dpf.c -lm || exit
grep -m1 'model name' /proc/cpuinfo
for a in "3 16" "3 24" "3 27" "4 16" "4 24" "4 27" "5 24"; do for run in 1 2 3; do $PIN ./dpf $a || exit; done; done
