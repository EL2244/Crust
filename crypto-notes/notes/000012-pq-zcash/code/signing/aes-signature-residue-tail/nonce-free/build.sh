#!/bin/bash
# needs OpenSSL; *_walk are the walking formats
set -e; cd "$(dirname "$0")"; mkdir -p build; A=../../../shared/aes-signer; C="g++ -std=c++17 -O2 -march=native -w -I. -DFB=68"
for f in sets test; do $C $A/$f.cpp -lcrypto -o build/$f; $C -DWALK=1 $A/$f.cpp -lcrypto -o build/$f"_walk"; done; $C hidden_outer.cpp -o build/hidden_outer
