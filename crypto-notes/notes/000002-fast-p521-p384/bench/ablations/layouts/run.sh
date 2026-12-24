#!/bin/sh
# run.sh MACHINE [check]: tests and times the forms, and writes ../results/MACHINE/layouts.csv (RESULTS: another place).
# check: gives the layouts to the layout checker instead. x86-64 Linux with gcc. BITS: added to the CPU feature word;
# CORES, PROCESSES, JOBS: see ../turns.sh.
set -eu
cd "$(dirname "$0")"
S=../../../code/small O=${OUT:-../../build/ablations/layouts}; mkdir -p "$O"
gcc -O2 -std=gnu99 -fno-jump-tables -Wall -Wno-unused-function -I$S/c -o "$O/layouts" layouts.c $(ls $S/c/*.c | grep -v -E '/(comb|curve)\.c') $S/asm/machine_x86_64.S
if [ "${2:-}" = check ]; then
    "$O/layouts" list | sort -u > "$O/list"; python3 $S/tools/schedules.py ../../../proofs/tools-schedule "$O" < "$O/list"
else
    sh ../turns.sh ${RESULTS:-../results}/$1/layouts.csv sh -c '"$0" time $1 > "$0.$$" && python3 phases.py < "$0.$$" && rm "$0.$$"' "$O/layouts" ${BITS:-0}
fi
