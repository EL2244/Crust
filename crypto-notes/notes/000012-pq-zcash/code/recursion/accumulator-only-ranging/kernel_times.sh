#!/bin/sh
# Builds the programs whose times Section G quotes (sh kernel_times.sh build),
# and runs each of them five times (sh kernel_times.sh run > kernel_times.out).
set -e
cd "$(dirname "$0")"
SHAPES="MODE=0,NSET=0 MODE=0,NSET=0,NKB=9 MODE=0,NSET=0,NKB=9,NFQ=11 MODE=2,NSET=3 MODE=0,NSET=3 MODE=1,NSET=2 MODE=0,NSET=0,LIMB=2 MODE=2,NSET=3,LIMB=2 MODE=1,NSET=2,LIMB=2"
DISCHARGE=../../sets/inherited-multiset-names/discharge
if [ "$1" = build ]; then
  cd fold
  for s in $SHAPES; do env $(echo $s | tr , ' ') sh build.sh; mv fold "fold.$s"; done
  TIMING=1 ./fold.MODE=2,NSET=3 >/dev/null   # writes sets.bin
  gcc -O3 -march=native ../seal/seal.c -o ../seal/seal -lgmp -lm
  gcc -O3 -march=native ../$DISCHARGE/discharge.c -o ../seal/discharge
else
  echo "# $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2 | sed 's/^ //'), one core, $(gcc --version | head -1)"
  cd fold
  for repeat in 1 2 3 4 5; do
    for s in $SHAPES; do echo "== fold $s"; TIMING=1 ./fold.$s | grep ' ms'; done
    echo "== product_tree"; ./product_tree
    echo "== seal"; ../seal/seal 2>&1 >/dev/null
    # arguments: log2 of the columns, seals, nibbles per cell of z, slots (one per column of a seal, and 8 more), runs
    for a in "10 4 5 236 3" "10 4 5 124 3" "9 1 5 65 3"; do echo "== discharge $a"; ../seal/discharge $a; done
  done
fi
