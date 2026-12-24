#!/bin/bash
# build.sh : bin/pay4096, bin/pay16384, bin/relay, and the ledger's programs. Needs AVX-512 with GFNI and VPCLMULQDQ.
set -e; cd "$(dirname "$0")"; mkdir -p bin; W=../../../shared/wallet-proof
(cd ..; cargo build --release -q) & pids="$pids $!"
bash ../circuits/history/build.sh
gcc -O3 -march=native -w -c $W/keccak8.c -I$W/../flat-proof -I$W/../binary-kernels -o bin/keccak8.o
gcc -O3 -march=native -c ../circuits/witness.c -o bin/witness.o
for rows in 4096 16384; do
  g++ -std=c++20 -O3 -march=native -fno-strict-aliasing -Wno-ignored-attributes -fopenmp -I$W "-DHISTORY(f)=history${rows}_##f" pay.cpp bin/keccak8.o bin/witness.o \
    ../circuits/history/bin/history$rows.o -o bin/pay$rows & pids="$pids $!"
done
g++ -std=c++20 -O3 -march=native -fno-strict-aliasing -Wno-ignored-attributes -I$W relay.cpp bin/keccak8.o -o bin/relay & pids="$pids $!"
for q in $pids; do wait $q; done
