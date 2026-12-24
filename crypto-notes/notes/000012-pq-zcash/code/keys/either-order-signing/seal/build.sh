#!/bin/bash
# build.sh: bin/seal-one and bin/seal-many, with the commands of shared/masked-seal/main.c, and their test builds. Needs what ../lane needs.
set -e; cd "$(dirname "$0")"; mkdir -p bin; K=../../../shared
F="-O3 -march=native -mprefer-vector-width=512 -fopenmp -fno-strict-aliasing -w -DWITH_LANE -I$K/binary-kernels -I$K/masked-seal -I../lane"
gcc $F -c $K/masked-seal/main.c -o bin/main.o & p=$!; gcc $F -c test.c -o bin/test.o & p="$p $!"
for s in one many; do for h in "" -DHOOKS; do g++ -std=gnu++17 -fpermissive $F $h $([ $s = one ] || echo -DMANY) -c lane.cpp -o bin/$s$h.o & p="$p $!"; done; done; for q in $p; do wait $q; done
for s in one many; do g++ -fopenmp bin/main.o bin/$s.o -o bin/seal-$s; g++ -fopenmp bin/test.o bin/$s-DHOOKS.o -o bin/test-$s; done
