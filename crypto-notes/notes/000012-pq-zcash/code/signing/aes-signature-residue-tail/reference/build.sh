#!/bin/bash
# BLAKE3 = folder of the BLAKE3 C sources. Needs AVX-512BW and OpenSSL.
set -e; cd "$(dirname "$0")"; B=build; mkdir -p $B
for f in blake3 blake3_dispatch blake3_portable; do gcc -O2 -fPIC -c -DBLAKE3_NO_AVX512 -DBLAKE3_NO_AVX2 -DBLAKE3_NO_SSE2 -DBLAKE3_NO_SSE41 "$BLAKE3/$f.c" -o $B/$f.o; done
for f in sign_verify reject_rank; do g++ -std=c++17 -O2 -march=native -w -I"$BLAKE3" $f.cpp $B/blake3*.o -lcrypto -o $B/$f; done
