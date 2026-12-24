#!/bin/bash
# build.sh : bin/compile, bin/step, bin/gates, bin/setup, bin/native.so, and the builds with test switches (-hooks). Needs AVX-512, GFNI, VPCLMULQDQ.
set -e; all() { for p in $(jobs -p); do wait $p; done; }; cd "$(dirname "$0")"; mkdir -p bin/o; S=../../../shared; N=$S/proof-node
A="-O3 -march=native -fopenmp -fno-strict-aliasing -w -DFORM=2 -DPROG_EMAP -DNW=6 -DFB0=1 -I. -I$N/batch -I$N/common"
for f in $N/batch/*.c $N/common/blake3_batch.c; do gcc $A -mprefer-vector-width=512 -DTYPES='"types.h"' -c $f -o bin/o/$(basename $f .c).o & done
gcc $A -DHOOKS -DTYPES='"types.h"' -c $N/batch/formats.c -o bin/formats-hooks.o; all
for h in "" -hooks; do
  F=bin/o/formats.o; [ $h ] && F=bin/formats-hooks.o
  gcc $A ${h:+-DHOOKS} step.c bin/o/{blake3,blake3_batch,commit,interpreter,tables}.o $F -lm -o bin/step$h &
  g++ $A -O1 -std=c++17 -fpermissive ${h:+-DHOOKS} -I../../../short-proofs/recursive-backend-block-proof/ranked compile.cc bin/o/{blake3,commit}.o $F -o bin/compile$h &
done
gcc $A gates.c bin/o/{blake3,commit,formats}.o -lm -o bin/gates &
(gcc $A -c setup.c -o bin/setup.o; g++ -std=c++20 -O2 -march=native -fopenmp -w -I$S/wallet-proof setup.cc bin/setup.o bin/o/{blake3,commit,formats,tables}.o -Wl,--wrap=b3 -o bin/setup) &
gcc $A -shared -fPIC native.c $N/batch/blake3.c -o bin/native.so; all
