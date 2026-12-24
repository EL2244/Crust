#!/bin/sh
set -e
cd "$(dirname "$0")"
g++ -O2 -std=c++17 near_coins.cpp -o near_coins
for a in "11 6 2 5" "23 6 4 5" "23 6 2 4" "13 8 2 6" "13 8 3 6" "17 8 3 6" "13 9 3 7" "11 7 2 5"; do ./near_coins $a; done
