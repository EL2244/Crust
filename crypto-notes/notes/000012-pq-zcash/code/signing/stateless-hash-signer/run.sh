#!/bin/sh
# writes every .out file of this folder
cd "$(dirname "$0")" || exit 1
mkdir -p build && gcc -O2 signer.c -o build/signer && (build/signer sign 256; build/signer flips) > signer.out
for f in figures cover toys device device_faults; do python3 $f.py > $f.out; done
