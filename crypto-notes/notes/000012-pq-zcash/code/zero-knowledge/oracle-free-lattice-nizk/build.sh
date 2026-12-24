#!/bin/sh
# options: -DNBIT=16|40|60|383 with -DNK=4|21|24|19 (cells = (NBIT+3)*8192; NK link rows)
cd "$(dirname "$0")" || exit 1
for t in *.cc; do g++ -O3 -march=native -std=c++17 "$@" "$t" -o "${t%.cc}" || exit 1; done
