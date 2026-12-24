#!/bin/sh
# Builds into build/ and writes the .out files. BLAKE3 names the folder of the BLAKE3 C sources.
set -e
cd "$(dirname "$0")"
mkdir -p build
cxx="g++ -std=c++17 -O3 -march=native -Wno-ignored-attributes"
for f in blake3 blake3_dispatch blake3_portable; do
  gcc -O2 -DBLAKE3_NO_SSE2 -DBLAKE3_NO_SSE41 -DBLAKE3_NO_AVX2 -DBLAKE3_NO_AVX512 -c "$BLAKE3/$f.c" -o "build/$f.o"
done
$cxx parts_test.cpp -o build/parts_test
$cxx -I"$BLAKE3" wallet_proof.cpp build/blake3*.o -o build/wallet_proof -lmvec
$cxx fault_samples.cpp -o build/fault_samples -lmvec
[ "$1" = build ] && exit
build/parts_test > parts_test.out
build/wallet_proof > wallet_proof.out
build/wallet_proof sample > build/samples
build/fault_samples >> build/samples
python3 verify.py < build/samples > verify.out
python3 mutants.py > mutants.out
{ grep -m1 'model name' /proc/cpuinfo; build/wallet_proof times; } > wallet_proof_times.out
