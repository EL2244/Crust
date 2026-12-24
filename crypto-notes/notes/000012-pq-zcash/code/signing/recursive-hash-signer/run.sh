#!/bin/sh
# writes every .out file of this folder
cd "$(dirname "$0")" || exit 1
export PYTHONHASHSEED=0
mkdir -p build && gcc -O2 -w signer.c -o build/signer || exit 1
(build/signer sign 256; build/signer flips; build/signer mirror) > signer.out && build/signer words 2 > words.out
for f in figures swap cover_count rows device device_wallet device_faults; do python3 $f.py > $f.out; done
