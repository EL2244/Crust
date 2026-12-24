#!/bin/bash
# builds libgate.a and test; link with: libgate.a -pthread
set -e
cd "$(dirname "$0")"
F="-O2 -fno-strict-aliasing -std=c++17 -w -pthread"
A="-mavx512f -mavx512bw -mavx512dq -mavx512vl -mavx512cd -mbmi -mbmi2 -mpopcnt -mlzcnt -mprfchw -mpclmul -mprefer-vector-width=512"
cc() { g++ $F "$@" & jobs="$jobs $!"; }
python3 emit_kernels.py > /dev/null; gcc -c kernels.S
cc $A -mgfni -mavx512vbmi -mavx512vbmi2 -mavx512bitalg -mvpclmulqdq -c gfni.cpp
cc $A -c avx512.cpp
cc -mavx2 -mpclmul -c gate.cpp
cc -mavx -mpclmul -DVW=2 -DID=2 -c portable.cpp -o p2.o
cc -mavx2 -mpclmul -DVW=4 -DID=4 -c portable.cpp -o p4.o
cc -mavx2 -mpclmul -mvpclmulqdq -DVW=4 -DID=5 -c portable.cpp -o p5.o
cc $A -DVW=8 -DID=8 -c portable.cpp -o p8.o
for j in $jobs; do wait $j; done
rm -f libgate.a; ar rcs libgate.a gate.o gfni.o avx512.o kernels.o p2.o p4.o p5.o p8.o; g++ $F test.cpp libgate.a -o test
