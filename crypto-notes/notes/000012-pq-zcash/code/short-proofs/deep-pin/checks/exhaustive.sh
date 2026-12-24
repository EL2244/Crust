#!/bin/sh
# Twelve shapes: L t k k2 t0 a n short maxP seed x1..xn
cd "$(dirname "$0")" || exit
g++ -O2 -w -o exhaustive exhaustive.cpp || exit
while read a; do ./exhaustive $a || exit; done <<E
2 2 2 2 1 2 4 0 1000 1 0 1 2 3
2 3 2 2 2 3 4 0 1000 1 0 1 2 3
2 5 2 2 2 3 4 0 1000 1 0 1 2 3
2 4 2 1 3 4 4 0 1000 1 0 1 2 3
2 3 2 2 2 3 5 0 1000 1 0 1 2 3 0
2 4 2 2 3 4 5 0 1000 1 0 1 2 3 1
2 3 3 2 2 4 6 0 1000 1 0 1 2 3 0 1
2 4 2 2 2 3 4 1 1000 1 0 1 2 3
2 6 2 2 3 4 4 1 1000 1 0 1 2 3
3 3 2 1 2 3 4 0 1000 1 0 1 2 3
3 3 2 1 3 4 4 0 1000 1 0 1 2 3
3 2 2 1 2 3 5 0 30 1 0 1 2 3 4
E
