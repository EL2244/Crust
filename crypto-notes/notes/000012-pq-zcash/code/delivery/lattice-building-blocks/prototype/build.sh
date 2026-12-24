#!/bin/sh
# Builds the programs named on the command line. BLAKE3 names the folder of BLAKE3's C sources.
set -e
cd "$(dirname "$0")"
mkdir -p build
if [ ! -f build/blake3.a ]; then
    for f in blake3.c blake3_dispatch.c blake3_portable.c blake3_sse2_x86-64_unix.S blake3_sse41_x86-64_unix.S \
             blake3_avx2_x86-64_unix.S blake3_avx512_x86-64_unix.S; do
        gcc -O3 -mavx512f -mavx512vl -c "$BLAKE3/$f" -o "build/$f.o"
    done
    ar rcs build/blake3.a build/*.o
fi
for p in "$@"; do g++ -std=c++17 -O3 -march=native -I"$BLAKE3" "$p.cpp" build/blake3.a -o "build/$p"; done
