#!/bin/sh
# Builds ./gates with seeds of 16 bytes and ./gates32 with seeds of 32 bytes.
set -e
cd "$(dirname "$0")"
id=$(cat *.c *.cpp *.h ../../../shared/gate-statement/*.h ../../../shared/simd/*.h | sha256sum | cut -c1-64)
for sb in 16 32; do
  gcc -O3 -march=native -fno-strict-aliasing -w -DSB=$sb -c commitment.c -o commitment.o
  clang++ -O3 -march=native -fno-integrated-as -fno-strict-aliasing -std=c++17 -w -DBUILD="\"$id\"" gates.cpp commitment.o -o gates$sb
done
mv gates16 gates
rm commitment.o
