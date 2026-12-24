#!/bin/sh
# Parameters, bounds, sizes and failure rates, the primality proof, then the prototypes.
# "sh run.sh time" writes balance_times.out only.
c++ -O3 -march=native -std=c++17 -o balance balance.cpp
if [ "$1" = time ]; then
  { grep -m1 'model name' /proc/cpuinfo; ./balance time; } > balance_times.out
else
  for p in sets search bounds sizes failures long_edge; do python3 -B $p.py > $p.out; done
  gp -q -f prime.gp > prime.out
  ./balance test > balance.out
fi
rm -f balance
