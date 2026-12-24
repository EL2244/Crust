#!/bin/bash
# the cells for base, lift and piles, columns (a) and (b)
cd "$(dirname "$0")" || exit; T=$(mktemp -d) || exit; trap 'rm -r "$T"' EXIT; set -e; gcc -O2 quantum_bits.c -lm -o "$T/q"
for x in none "lift 38.42 64 1.04" "piles 38.42 32 1.015" "piles 38.42 32 1.02" "piles 38 32 1.04" "piles 38.42 64 1.06" "piles 38.42 64 1.25"; do "$T/q" a $x; "$T/q" b $x; done; "$T/q" a piles 38.42 64 1.06 3
