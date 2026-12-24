#!/bin/sh
cd "$(dirname "$0")" || exit 1; mkdir -p build
g++ -O2 -march=native -std=c++17 -w -I../../../shared/aes-signer/suite-c wires.cpp -o build/wires && build/wires
