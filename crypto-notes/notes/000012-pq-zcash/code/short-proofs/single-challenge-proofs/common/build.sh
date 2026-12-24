#!/bin/sh
# build.sh SOURCE.cpp: compiles a wallet with the portable part of the BLAKE3 C library, which the tests compare against
set -e
B=${BLAKE3:?set BLAKE3 to the c/ folder of the BLAKE3 sources}
for f in blake3 blake3_dispatch blake3_portable; do
  gcc -O2 -DBLAKE3_NO_SSE2 -DBLAKE3_NO_SSE41 -DBLAKE3_NO_AVX2 -DBLAKE3_NO_AVX512 -c "$B/$f.c" -o $f.o
done
g++ -std=c++20 -O3 -march=native -fno-strict-aliasing -Wno-ignored-attributes -I"$B" "$1" blake3.o blake3_dispatch.o blake3_portable.o -lgmpxx -lgmp -o "${1%.cpp}"
rm blake3.o blake3_dispatch.o blake3_portable.o
