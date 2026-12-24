#!/bin/sh
# builds into ./bin; BLAKE3 = folder of the BLAKE3 C sources
set -e
cd "$(dirname "$0")"
mkdir -p bin
for f in blake3.c blake3_dispatch.c blake3_portable.c blake3_sse2_x86-64_unix.S blake3_sse41_x86-64_unix.S \
  blake3_avx2_x86-64_unix.S blake3_avx512_x86-64_unix.S; do
  clang -O3 -c "$BLAKE3/$f" -o "bin/$f.o"
done
cxx="clang++ -std=c++20 -O3 -march=icelake-server -mprefer-vector-width=512 -Wall -Wno-unused-function -I$BLAKE3"
for p in tests costs forgery; do $cxx $p.cpp bin/*.o -o bin/$p; done
$cxx -DFLOAT_BOUND forgery.cpp bin/*.o -o bin/forgery-float
