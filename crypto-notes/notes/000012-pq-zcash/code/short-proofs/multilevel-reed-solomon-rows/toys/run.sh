#!/bin/bash
# run.sh: builds and runs the toys; each writes NAME.out
set -e
cd "$(dirname "$0")"; B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
g++ -O2 -std=c++17 -o "$B"/one_row one_row.cpp
for a in "0 4000" "1 4000" "2 240" "3 150000" "4 40000" "5 40000" "6 1600"; do echo "== $a"; "$B"/one_row $a; done > one_row.out
for n in sampled_fold layouts; do python3 $n.py > $n.out; done
