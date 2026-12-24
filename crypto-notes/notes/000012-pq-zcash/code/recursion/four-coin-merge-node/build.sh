#!/bin/sh
# BLAKE3 = folder of the BLAKE3 C sources. Builds the programs into ./bin.
set -e
cd "$(dirname "$0")"
mkdir -p bin
for f in blake3.c blake3_dispatch.c blake3_portable.c blake3_sse2_x86-64_unix.S blake3_sse41_x86-64_unix.S \
  blake3_avx2_x86-64_unix.S blake3_avx512_x86-64_unix.S; do
  gcc -O3 -c "$BLAKE3/$f" -o "bin/${f%.*}.o"
done
xargs -P 4 -L 1 sh -c 'g++ -std=c++17 -O3 -march=native -mprefer-vector-width=512 -Wall -I"$BLAKE3" "$@" bin/blake3*.o -o "bin/$0"' <<EOF
tests tests.cpp
tests-symbols tests.cpp -DSYMBOLS=1
times times.cpp
times-symbols times.cpp -DSYMBOLS=1
attacks attacks.cpp
attacks-input attacks.cpp -DWEAK_NO_INPUT
attacks-cut attacks.cpp -DWEAK_CUT_TOKEN
attacks-modulus attacks.cpp -DWEAK_SMALL_Q
EOF
