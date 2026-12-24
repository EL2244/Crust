#!/bin/sh
# Builds the prototype and writes every .out file. With the argument "time" it also measures again, on one core.
cd "$(dirname "$0")" && cc -O3 -march=native page.c -o page || exit 1
./page > page.out || exit 1
if [ "$1" = time ]; then
  for i in 1 2 3; do ./page time > run$i.txt || exit 1; done
  python3 median.py run1.txt run2.txt run3.txt > run.txt && mv run.txt times.out && rm run1.txt run2.txt run3.txt || exit 1
fi
for p in toys costs floors subfield_list base_iop; do python3 $p.py > $p.out || exit 1; done
