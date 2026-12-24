#!/bin/sh
# builds every program into ./bin
set -e
cd "$(dirname "$0")"
mkdir -p bin
CXX="g++ -std=c++20 -O2 -march=native -w"
both() { # name, flags
  $CXX -DHASHED $2 tuned/merge.cpp -o bin/$1-hashed &
  $CXX $2 tuned/merge.cpp -o bin/$1-riding
  wait $! || exit 1
}
$CXX kernels_test.cpp -o bin/kernels-test
both tuned
both tuned-late -DLATE
for c in NO_CLAIM_62 NO_CLAIMS_61_63 NO_PUBLIC_RANGES SYMBOL_OUTSIDE_LINK \
         SYMBOL_READS_PLANES FREE_IDLE_ROWS NO_PLANE_CAP ONE_CLAIM; do
  both control-$c -DCONTROL=$c
done
both control-ONE_CLAIM-late "-DCONTROL=ONE_CLAIM -DLATE"
