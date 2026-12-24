#!/bin/bash
# build.sh [port] : bin/history4096.o and bin/history16384.o (history.h), and the tools bin/history4096, bin/history16384
set -e; cd "$(dirname "$0")"; mkdir -p bin; C=../../../../sets/pruned-epoch-nonspend/child
A="-march=native -mprefer-vector-width=512"; [ "$1" != port ] || A="-DPORT -march=x86-64-v3 -mpclmul"
O="-std=gnu++17 -O3 -fno-strict-aliasing -fno-aggressive-loop-optimizations -DCAPPED -w -Wno-narrowing -Wno-psabi $A -I$C/common -I$C/fast"
gcc -O3 $A -c ../witness.c -o bin/witness.o
g++ $O -DROWS4096 -c history.cpp -o bin/history4096.o & pids="$pids $!"
g++ $O -c history.cpp -o bin/history16384.o & pids="$pids $!"
g++ $O -DROWS4096 -DTOOL history.cpp bin/witness.o -o bin/history4096 & pids="$pids $!"
g++ $O -DTOOL history.cpp bin/witness.o -o bin/history16384 & pids="$pids $!"
for q in $pids; do wait $q; done
