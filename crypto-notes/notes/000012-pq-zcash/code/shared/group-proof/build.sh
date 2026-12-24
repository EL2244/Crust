#!/bin/bash
# build.sh OUT FLAGS.. : compiles circuit.cpp and main.cpp of the current folder with this engine (AVX-512 with VBMI, VBMI2 and GFNI)
# The two -fno flags are required. The engine reads the same memory as bytes, words and vectors, and some loops (rounds.h) walk
# an array of structs by indexing past the end of the first one's member array. -w hides warnings, such as those on branches that only tests take.
E=$(dirname "$0"); out=$1; shift
g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -fno-aggressive-loop-optimizations -w -mno-vzeroupper \
  -I"$E" -I"$E/../tower-kernels" "$@" circuit.cpp main.cpp -o "$out" || exit 1
