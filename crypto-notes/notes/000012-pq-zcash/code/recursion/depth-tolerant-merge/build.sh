#!/bin/sh
# builds the programs into ./bin; BLAKE3 names the folder of the BLAKE3 C sources
set -e
cd "$(dirname "$0")"
mkdir -p bin
if [ ! -f bin/libblake3.a ]; then
  for f in blake3.c blake3_dispatch.c blake3_portable.c blake3_sse2_x86-64_unix.S \
           blake3_sse41_x86-64_unix.S blake3_avx2_x86-64_unix.S blake3_avx512_x86-64_unix.S; do
    gcc -O3 -c "$BLAKE3/$f" -o "bin/$f.o"
  done
  ar rcs bin/libblake3.a bin/*.o
  rm bin/*.o
fi
for p in ${@:-make_leaves leaf_test node_test program_test seal_test graphs objects phases}; do
  ${CXX:-g++} -std=c++17 -O3 -march=native -w -I"$BLAKE3" $p.cpp bin/libblake3.a -o bin/$p
done
