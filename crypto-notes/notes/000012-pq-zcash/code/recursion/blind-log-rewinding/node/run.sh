#!/bin/sh
# arguments: grid width, provers (ticks and entries depend on their number), levels, byte flips at the validator, grinding bits, skip empty cohorts
set -e
cd "$(dirname "$0")"
g++ -std=c++17 -O2 -march=native -mprefer-vector-width=512 -fno-strict-aliasing -w -mno-vzeroupper -I../../../shared/tower-kernels/node -I../../../shared/tower-kernels blind_log.cpp -o blind_log -pthread
ulimit -s 262144
./blind_log 22 3 32 340 24 0
./blind_log 27 3 32 0 16 0
