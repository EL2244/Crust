#!/bin/sh
# times the layers, plain Keccak, and the commitment with its opening; run after build.sh
# sh times.sh: one core, prints times.out.   sh times.sh 12: twelve copies at once on twelve cores, prints times-parallel.out
cd "$(dirname "$0")" || exit 1
[ -x prover/layers ] || { echo "run build.sh first" >&2; exit 1; }
grep -m1 'model name' /proc/cpuinfo | cut -d: -f2
if [ -n "$1" ]; then
  for p in "prover/layers 9 12 3 0 10" "prover/layers 10 24 3 0 5" "opening/opening 336 5"; do
    echo "== $1 copies of $p"; for i in $(seq $1); do $p | head -1 | grep -o 'us/call best [0-9.]* mean [0-9.]*' & done; wait
  done; exit
fi
prover/plain 12; prover/plain 24
for a in "4 12 3 0 100" "6 12 3 0 40" "8 12 3 0 20" "9 12 3 0 20" "10 12 3 0 10" "11 12 3 0 5" "4 24 3 0 50" "9 24 3 0 10" "10 24 3 0 5"; do
  prover/layers $a | head -1 | cut -d'|' -f1,2,5
done
for r in 168 336; do opening/opening $r 10; done
