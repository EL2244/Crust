#!/bin/bash
# run.sh: all counts from towers.txt. run.sh all: first rebuilds towers.txt and other_fit.out with the optimiser.
cd "$(dirname "$0")"; P=python3
if [ "$1" = all ]; then B=$(mktemp -d) || exit; trap 'rm -rf "$B"' EXIT; g++ -O2 -fopenmp -std=c++17 -o $B/optimiser optimiser.cpp; while read l; do $B/optimiser $l 2>/dev/null | grep '^W'; done < jobs.txt | LC_ALL=C sort > towers.txt; bash other_fit.sh > other_fit.out; fi
set -e
grep -v 'circ=\|fo=\|frs=\|ideal=\|CM=\|X3=' towers.txt | $P tower_count.py > tower_count.out
$P tower_count.py < parameter_towers.txt > parameter_towers.out
grep 'jp=1' towers.txt | grep -v frs | $P outside_values.py > outside_values.out
for n in sizes savings ranges level_counts seeded_levels seed_bound sampled_folds folded_radius; do $P $n.py > $n.out; done
