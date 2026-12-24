#!/bin/bash
# build.sh : the compilers of the key proof's program and of the authority side, and the tower's circuit compiler and filler -> bin/
set -e; cd "$(dirname "$0")"; mkdir -p bin; W=../../../shared/wallet-proof; T=../../../systems/tower-specification/circuits
gcc -O2 -march=native -c $T/witness.c -o bin/witness.o
for f in row_program side_program; do g++ -std=c++20 -O2 -march=native -I$W $f.cpp -o bin/$f; done
g++ -std=c++20 -O2 -march=native $T/compile.cpp bin/witness.o -o bin/compile
gcc -O2 -march=native $T/fill.c bin/witness.o -o bin/fill
