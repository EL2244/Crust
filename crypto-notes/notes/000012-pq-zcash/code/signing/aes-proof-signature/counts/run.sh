#!/bin/sh
# usage: sh run.sh          prints calls.out
#        sh run.sh times    prints times.out
# BLAKE3 = folder of the BLAKE3 C sources
cd "$(dirname "$0")" || exit 1; S=../../../shared/aes-signer
mkdir -p build
for f in blake3.c blake3_dispatch.c blake3_portable.c blake3_sse2_x86-64_unix.S blake3_sse41_x86-64_unix.S blake3_avx2_x86-64_unix.S blake3_avx512_x86-64_unix.S; do
  gcc -O3 -c "$BLAKE3/$f" -o "build/$f.o" || exit 1
done
g++ -O2 -march=native -std=c++17 -w -DFB=80 -I"$BLAKE3" -I$S -I$S/suite-p calls.cpp build/*.o -o build/calls && build/calls $1
