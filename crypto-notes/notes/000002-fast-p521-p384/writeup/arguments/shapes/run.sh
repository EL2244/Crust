#!/bin/sh
# usage: sh run.sh   writes out/; prices.csv is what bench/ablations/shapes/prices.py derives from the Ice Lake rows
. "$(dirname "$0")/../../keep.sh"
prices() { python3 ../../../bench/ablations/shapes/prices.py ../../../bench/ablations/results/$1/shapes.csv; }
cores() { for m in granite-rapids sapphire-rapids zen-4 zen-5; do prices $m > $B/prices; echo "$m, $(python3 chain_shapes.py $B/prices)"; done; }
prices ice-lake | diff prices.csv - >&2
keep chain_shapes.txt python3 chain_shapes.py
keep cores.txt cores
