#!/bin/bash
# BLAKE3 = folder of the BLAKE3 C sources, LLD = ARM-capable ld.lld; needs clang, llvm tools and the Python package blake3; ../reference/build.sh and run.sh run first
set -e; mkdir -p build; C="g++ -std=c++17 -O2 -march=native -w -shared -fPIC"
$C core.cc -o build/core.so; $C step.cc -o build/step.so; $C -I$BLAKE3 -I../reference reference.cpp ../reference/build/blake3*.o -o build/reference.so
python3 kernels.py; for x in plain "vec -DVEC" "fixedcoins -DFIXC=1" "c-nocmp -DNOCMP"; do python3 image.py build/$x; done
