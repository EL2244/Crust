#!/bin/bash
# run.sh : builds the link, and writes files.out, tests.out, rounds.out and times.out
set -e; cd "$(dirname "$0")"
bash build.sh > files.out
for s in one many; do work/test $s work/$s; done > tests.out
{ for k in 576 608; do python3 shapes.py $k; done; python3 shapes.py 576 $(sed -n 's/^one //p' shapes.txt); python3 shapes.py 608 $(sed -n 's/^many //p' shapes.txt); } > rounds.out
OUT=work/portable KEYS=$PWD/work/keys PROGRAMS="circuit/pack emit bench" bash build.sh portable > /dev/null
{ grep -m1 'model name' /proc/cpuinfo
  for b in work work/portable; do echo "== $b"; for s in one many; do $TIMED $b/bench $s work/$s 41; done; done; } > times.out 2>&1
