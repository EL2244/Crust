#!/bin/sh
# run.sh MACHINE [DIRECTORY]...: all comparisons, or those of some directories, into results/MACHINE/, and results/summary.csv.
# CORES: quiet cores, one thread of each ("2 3 4 5"; default: all allowed).
set -eu
cd "$(dirname "$0")"
m=$1; shift
[ $# -gt 0 ] || set -- programs catalogue shapes multiples eight double-base layouts tables divsteps verification orders routines methods scalar vector
export CORES="${CORES:-$(python3 -c 'import os; print(*sorted(os.sched_getaffinity(0)))')}"
for d; do taskset -c "$(echo $CORES | tr ' ' ,)" sh $d/run.sh $m; done
python3 summary.py
