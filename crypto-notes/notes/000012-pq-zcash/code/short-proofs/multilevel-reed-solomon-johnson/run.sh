#!/bin/bash
# run.sh [NAME ...]: builds and runs the toys; each writes NAME.out
set -e
cd "$(dirname "$0")"; B=$(mktemp -d); trap 'rm -rf "$B"' EXIT
each() { n=$1; shift; for a in "$@"; do echo "== $a"; "$B"/$n $a; done; }
cases() { case $1 in
named_tower) each $1 "0 500" "1 500" "2 500" "3 500" "4 2000" "5 500";;
side_oracle) each $1 "0 300" "1 300" "2 300" "3 300" "4 3000000";;
naming_lemmas) each $1 hash live wide affine products name;;
live_responses) "$B"/$1;;
esac; }
for n in ${@:-named_tower side_oracle naming_lemmas live_responses binary_fields hash_weights}; do
  if [ -f $n.cpp ]; then g++ -O2 -std=c++17 -o "$B"/$n $n.cpp; cases $n > $n.out; else python3 $n.py > $n.out; fi
done
