#!/bin/sh
# Writes the .out files (Python 3, no packages). JOBS sets the number of processes. The numbers are seed ranges or seed counts.
set -e; cd "$(dirname "$0")"; P=python3; export PYTHONHASHSEED=1
$P attacks.py > attacks.out
$P breaks.py plant > breaks_plant.out
$P hop_order.py > hop_order.out
$P exact.py > exact.out
$P epoch_rules.py > epoch_rules.out
$P privacy.py pairs 0 1500 > privacy_pairs.out
(ONE=1 $P privacy.py pairs 0 2000; ONE=1 $P privacy.py drop 0 100) > privacy_one_epoch.out
$P privacy.py table 0 3000 > privacy_table.out
$P privacy_controls.py > privacy_controls.out
($P views.py view 0 2000; $P views.py solvency 0 4000) > views.out
$P search.py power 1000 > search_power.out
$P search.py full 0 20000 > search_full.out
$P breaks.py walk 10 > breaks_walk.out
