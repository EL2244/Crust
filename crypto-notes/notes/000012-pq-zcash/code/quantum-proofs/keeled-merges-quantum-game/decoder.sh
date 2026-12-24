#!/bin/sh
# Writes decoder.out.
cd "$(dirname "$0")" || exit 1
gcc -O2 -mpclmul decoder.c -o decoder || exit 1
for a in "4096 64 7" "3000 100 3" "12544 784 4" "50176 784 5" "50176 784 7" "25088 392 10" "50176 196 7"; do ./decoder $a || exit 1; done > decoder.out
rm decoder
