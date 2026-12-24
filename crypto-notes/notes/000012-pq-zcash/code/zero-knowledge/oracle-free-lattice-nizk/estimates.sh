#!/bin/sh
# arguments of each run: NBIT NK strings attempts log2(Gamma_2) log2(Gamma_3); writes estimates.out
cd "$(dirname "$0")" || exit 1
run() { g++ -O3 -march=native -std=c++17 -DNBIT=$1 -DNK=$2 estimates.cc -o estimates_sized && shift 2 && ./estimates_sized "$@" || exit 1; }
{ run 16 4 1000 2000 76.3 75.3; run 40 21 1000 500 77.4 76.1; run 60 24 1000 500 77.9 76.5; run 383 19 300 100 80.3 78.5; } > estimates.out
rm estimates_sized
