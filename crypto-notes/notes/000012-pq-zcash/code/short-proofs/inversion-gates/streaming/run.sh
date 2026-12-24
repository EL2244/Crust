#!/bin/sh
# After build.sh: writes stream.out, emulate.out and faults.out.
set -e
cd "$(dirname "$0")"
./stream 400 > stream.out
for p in 1 2; do python3 emulate.py pass$p.elf 1 out$p.bin; done > emulate.out
./stream > /dev/null
cmp out1.bin proof.bin
python3 faults.py > faults.out
