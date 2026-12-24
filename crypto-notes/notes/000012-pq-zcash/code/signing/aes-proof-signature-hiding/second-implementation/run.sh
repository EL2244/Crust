#!/bin/bash
# run.sh [DIR]: DIR = output of shared/aes-signer/build.sh c
cd "$(dirname "$0")" || exit 1; V=${1:-../../../shared/aes-signer/build/c}; mkdir -p build; g++ -std=c++17 -O2 -march=native -fopenmp -w signer.cpp -o build/signer || exit 1
set -eo pipefail
python3 compare.py "$V"
build/signer n | "$V/verify-lines" | awk '{n++;e+=($3==$5)} END{print "verdicts equal to the reference",e,"of",n; exit (!n || e != n)}'
build/signer t; build/signer t5; P4=000102030405060708090a0b0c0d0e0f build/signer t5
