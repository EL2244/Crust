#!/bin/sh
# run.sh MACHINE [scan]: writes ../results/MACHINE/tables.csv (RESULTS: another place). x86-64 Linux with AVX-512, gcc and
# clang. CORES, PROCESSES, JOBS: see ../turns.sh.
set -eu
cd "$(dirname "$0")"
m=$1; shift; [ $# -gt 0 ] || set -- scan
O=${OUT:-../../build/ablations/tables} R=${RESULTS:-../results}/$m; mkdir -p "$O"
for step; do case $step in
scan)
    for cc in clang gcc; do for n in 32 64 128; do $cc -O2 -DN=$n -DCOMPILER="\"C $cc\"" -o "$O/scan-$cc-$n" scan.c; done; done
    sh ../turns.sh "$R/tables.csv" sh -c 'for s in "$0"/scan-*-?? "$0"/scan-*-???; do $s || exit 1; done' "$O" ;;
esac; done
