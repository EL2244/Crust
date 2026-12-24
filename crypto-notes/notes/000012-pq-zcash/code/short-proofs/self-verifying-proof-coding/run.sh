#!/bin/sh
# all counts of this folder
set -e
cd "$(dirname "$0")"
python3 rounds.py > rounds.out
python3 shapes.py > shapes.out
{ python3 search.py; for s in seven cubic; do echo pool $s; python3 search.py pool $s; done
  python3 search.py seal cubic 2672 0 64000; python3 search.py seal seven 2672 16 64000
  for a in "cubic 2672 0" "seven 2672 16" "seven 2672 0"; do echo front $a; python3 search.py front $a; done; } > search.out
{ python3 inner.py mixed; python3 inner.py unique; } > inner.out
{ python3 closing.py mixed pool; python3 closing.py mixed rest 3094 6528; python3 closing.py unique pool; python3 closing.py unique rest 6255 12832; } > closing.out
gcc -O2 -fopenmp -w cube_root_check.c -o cube_root_check
for a in "3 6 4" "3 7 4" "3 7 5" "3 8 5" "4 6 4" "4 7 5" "4 7 4"; do ./cube_root_check $a; done > cube_root_check.out
python3 times.py > times.out
