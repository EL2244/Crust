#!/bin/sh
cd "$(dirname "$0")" || exit
for a in "2 12 0 assets" "5 27 1 assets" "2 9 0 binomial 11" "3 10 0 binomial 11" "5 22 1 binomial 22"; do
  python3 search.py $a || exit
done
