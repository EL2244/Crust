#!/bin/bash
# four signatures of format 5 on Keccak-p[1600,12], each checked in rows
cd "$(dirname "$0")" || exit 1; A=../../../shared/aes-signer; mkdir -p build; rm -f build/seed?.json
g++ -std=c++17 -O2 -march=native -w -DSIGNER_HASH='"keccak.h"' -I$A/suite-c $A/sets.cpp -o build/sets -lcrypto || exit 1
for s in 1 2 3 4; do echo -n "seed $s: "; F=5 Q=10 SD=$s build/sets 1 864 5 8 27 6 0 0 135 5 1 build/seed$s.json || exit 1; done; python3 rows.py build/seed?.json
