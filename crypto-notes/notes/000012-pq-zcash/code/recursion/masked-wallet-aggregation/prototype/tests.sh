#!/bin/sh
# tests.sh IMAGE RECORDS TABLE WORK : builds the seal and writes tests.out and loading.out. Lean's verdicts are added if SEALCHECK names its checker.
set -e
here=$(cd "$(dirname "$0")" && pwd); src=$here/../../../shared; mkdir -p $4/forged
for p in main:seal test:test; do gcc -O3 -march=native -fopenmp -fno-strict-aliasing -I$src/binary-kernels $src/masked-seal/${p%:*}.c -o $4/${p#*:}; done
for g in 15 200; do
  mkdir -p $4/g$g; python3 $here/../circuit/pack.py $1 $2 $4/g$g $g $3
  for l in list list-marked; do echo "== $g groups, $l"; $4/test $1 $4/g$g/$l $4/g$g/records $4/forged
    for f in $4/forged/*; do
      echo "$(basename $f), second verifier:" $(python3 $here/../second-verifier/verify.py $1 $4/g$g/$l $f) ${SEALCHECK:+"| Lean:" $(ulimit -s unlimited; $SEALCHECK seal $1 $4/g$g/$l $f 2> /dev/null | cut -d' ' -f2)} > $f.verdict &
    done; wait; cat $4/forged/*.verdict; rm "${4:?}"/forged/*
  done
done > $here/tests.out
python3 $here/loading.py $4/seal $1 $4/g15/list > $here/loading.out
