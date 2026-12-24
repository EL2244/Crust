#!/bin/bash
# Least times to sign and verify, in both forms, on one build of the BLAKE3 library; mean over 200 keys. Writes times.out.
# BLAKE3 = folder of the BLAKE3 C sources.
set -e; A=../../../shared/aes-signer; B=$PWD/build/times
bash $A/build.sh p $B
g++ -std=c++17 -O2 -march=native -w -I$BLAKE3 sign_verify.cpp $B/libb3.a -lcrypto -o $B/sign_verify
{ echo "81 $(F=81 Q=200 $B/sets 1 3328 7 8 15 5 10 6 107 5 0 2>&1 > /dev/null)"
  echo "82 $(F=82 Q=200 $B/sets 1 1024 6 8 20 5 0 9 98 5 0 2>&1 > /dev/null)"
  head -7 formats.txt | while read a; do set -- $a; echo "$2 $(TIME=1 Q=200 $B/sign_verify $a | tail -1)"; done; } > times.out
