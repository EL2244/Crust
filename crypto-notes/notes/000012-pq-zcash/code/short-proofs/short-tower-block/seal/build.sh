#!/bin/bash
# build.sh : bin/seal. Needs AVX-512 with GFNI and VPCLMULQDQ.
set -e
cd "$(dirname "$0")"
mkdir -p bin
K=../../../shared
N=$K/proof-node/batch
B=$K/wallet-proof/batch
F="-O3 -fopenmp -march=native -fno-strict-aliasing -mprefer-vector-width=512 -w -DPROG_EMAP -I$K/flat-proof -I$K/binary-kernels"
for f in $N/commit $N/blake3 $B/opening ../transcript ../oracle; do
  gcc $F -DFORM=4 -DSEAL -DFB0=1 -DNW=2 -I.. -iquote $N -iquote $N/../common -c $f.c -o bin/$(basename $f).o & pids="$pids $!"
done
gcc -I$B $F -DNODE -c $K/keccak-batch/layers.c -o bin/layers.o & pids="$pids $!"
for q in $pids; do wait $q; done
g++ -std=gnu++17 -fpermissive $F -I$B -I.. seal.cc bin/*.o -lm -o bin/seal
