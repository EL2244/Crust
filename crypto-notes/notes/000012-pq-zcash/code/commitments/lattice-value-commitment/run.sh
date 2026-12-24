#!/bin/sh
# Builds into build/ and writes the .out files.
set -e
cd "$(dirname "$0")"
mkdir -p build
proof=../../quantum-proofs/quantum-lattice-fold-extraction/proof
cc -O3 -march=native commit.c -o build/commit -lm
cc -O3 -march=native -c commitment.c -o build/commitment.o
g++ -std=c++17 -O3 -march=native -Wno-ignored-attributes -I"$proof" proofs.cpp build/commitment.o -o build/proofs -lmvec
[ "$1" = build ] && exit
python3 params.py > params.out
python3 wagner.py > wagner.out
python3 close_shape.py > close_shape.out
build/proofs > proofs.out
build/proofs sample > build/sample
python3 second_verifier.py < build/sample > second_verifier.out
machine() { grep -m1 'model name' /proc/cpuinfo; }
{ machine; build/commit 2>&1 > commit.out; } > commit_times.out
{ machine; build/proofs times; } > proofs_times.out
