#!/bin/bash
# host tools and parameter headers; BLAKE3 = folder of the BLAKE3 C sources; ../reference/build.sh runs first
set -e; mkdir -p build; C="g++ -std=c++17 -O2 -march=native -w"
for f in shown hidden; do $C -I$BLAKE3 -I../reference vectors_$f.cpp ../reference/build/blake3*.o -o build/vectors_$f; done; $C -I../nonce-free vectors_nonce_free.cpp -o build/vectors_nonce_free
A=../../../shared/aes-signer; $C -DFB=80 -I$BLAKE3 -I$A/suite-p $A/device/vectors.cpp ../reference/build/blake3*.o -o build/vectors_column_check
for f in 85 86 87 88 92 93; do build/vectors_shown $f > build/p$f.h; done; for f in 89 96 97; do build/vectors_hidden $f > build/p$f.h; done
