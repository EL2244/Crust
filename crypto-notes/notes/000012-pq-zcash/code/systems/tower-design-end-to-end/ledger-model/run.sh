#!/bin/sh
# Writes the .out files (Python 3, no packages). JOBS sets the number of processes. The numbers are seed ranges.
set -e; cd "$(dirname "$0")"; P=python3; export PYTHONHASHSEED=1
$P joins.py attacks > joins_attacks.out
$P joins.py anchors 0 300 > joins_anchors.out
$P joins.py authority 0 300 > joins_authority.out
$P joins.py mints 0 150 > joins_mints.out
($P mixed_pairs.py pairs 0 80; WEAK=1 $P mixed_pairs.py pairs 80 160; WEAK=1 $P mixed_pairs.py drop 0 40) > mixed_pairs.out
