#!/bin/bash
# time.sh build|run : times the records of set A at K = 256, with 38 tops in each epoch tree and with full tables, on both oracles (PIN: the command that pins a run to one core)
cd "$(dirname "$0")"; H=$PWD; C=$H/../../../..; O=$H/../build-time; mkdir -p $O
[ $1 = build ] || for p in a-38 a-342 a-s0-38; do for f in 0 1; do [ -x $O/$p-$f/time ] || { echo "run time.sh build first" >&2; exit 1; }; done; done
for s in "a 8 38" "a 8 342" "a-s0 4 38"; do set -- $s $1; for f in 0 1; do d=$O/$1-$3-$f
  if [ $4 = build ]; then BLAKE2B_CHAIN=$f TOPS=$3 bash $C/shared/flat-releases/releases.sh $1 256 8 $d || exit 1; g++ -std=gnu++17 -O2 -w -fpermissive -march=native -DMU=$2 -idirafter $C/quantum-proofs/quantum-ledger-reductions-set/toy-build/records time_records.cpp $d/words.o -o $d/time || exit 1
  else echo "$1, $3 tops, $([ $f = 1 ] && echo chain || echo BLAKE3): $(${PIN:-taskset -c 0} $d/time $d)"; fi; done; set -- $4; done
[ $1 = build ] || grep -m1 'model name' /proc/cpuinfo
