#!/bin/sh
# Builds the prototype and writes bind.out. With the argument "time" it also measures again, on one core.
cd "$(dirname "$0")" && cc -O3 -march=native bind.c -o bind || exit 1
./bind > bind.out || exit 1
if [ "$1" = time ]; then for i in 1 2 3; do ./bind time > run$i.txt || exit 1; done; python3 ../stored-polynomial-oracle/median.py run1.txt run2.txt run3.txt > times.out || exit 1; rm run1.txt run2.txt run3.txt; fi
