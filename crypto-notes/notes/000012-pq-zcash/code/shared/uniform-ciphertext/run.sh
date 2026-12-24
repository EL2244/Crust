#!/bin/sh
# Builds the library and the timing program, and writes the outputs.
set -e
cd "$(dirname "$0")"
cc -O2 -shared -fPIC -o libuc.so code.c kem.c
python3 digits.py > digits.out
python3 tests.py > tests.out
python3 mutants.py > mutants.out
cc -O2 -o bench bench.c -lcrypto && ./bench
