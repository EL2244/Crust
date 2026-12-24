#!/bin/bash
# build.sh : union, format, prove, prove_test, compile, compile_test, check and extract -> bin/. Needs AVX-512 with GFNI and VPCLMULQDQ.
set -e
cd "$(dirname "$0")"
mkdir -p bin
K=../..
N=$K/proof-node/batch
F="-O3 -fopenmp -march=native -fno-strict-aliasing -mprefer-vector-width=512 -w -DPROG_EMAP -I$K/flat-proof -I$K/binary-kernels"
G="-DFORM=1 -DFB0=1 -iquote $N -iquote $N/../common"
X="g++ -std=gnu++17 -fpermissive $F"
p=
for f in $N/commit $N/blake3 $N/formats opening record; do gcc $F $G -DNW=2 -c $f.c -o bin/$(basename $f).o & p="$p $!"; done
gcc -I. $F -DNODE -c $K/keccak-batch/layers.c -o bin/layers.o & p="$p $!"
gcc $F $G -DNW=6 -DGB2=8 check.c $N/*.c -lm -o bin/check & p="$p $!"
for q in $p; do wait $q || exit 1; done
p=
$X union.cc -o bin/union & p="$p $!"
$X format.cc bin/{opening,commit,blake3}.o -lm -o bin/format & p="$p $!"
$X prove.cc bin/{layers,opening,commit,blake3}.o -lm -o bin/prove & p="$p $!"
$X -DHOOKS prove.cc bin/{layers,opening,commit,blake3}.o -lm -o bin/prove_test & p="$p $!"
$X extract.cc bin/{layers,opening,record,blake3}.o -lm -o bin/extract & p="$p $!"
$X -O2 $G -DNW=2 -DFIN_TERMS=48 compile.cc bin/{commit,blake3,formats}.o -o bin/compile & p="$p $!"
$X -O2 $G -DHOOKS -DNW=2 -DFIN_TERMS=48 compile.cc bin/{commit,blake3,formats}.o -o bin/compile_test & p="$p $!"
for q in $p; do wait $q || exit 1; done
