#!/bin/sh
# run.sh [MACHINE]: builds and tests the programs that this processor runs, with each planted fault; with MACHINE it also
# times them, each process on one of CORES, and writes ../results/MACHINE/methods.csv (RESULTS names another folder).
# ONLY: the programs to take. COMPILERS: "gcc clang". RUNS: processes for each program.
set -eu
cd "$(dirname "$0")"
OUT=${OUT:-../../build/ablations/methods}; mkdir -p $OUT; : > $OUT/rows.txt
for f in ${ONLY:-*.c}; do
    p=${f%.c}; lacks=
    for x in $(sed -n 's|^// needs:||p' $p.c); do [ $x = $(uname -m) ] || grep -qw $x /proc/cpuinfo || lacks=$x; done
    [ -z "$lacks" ] || { echo "$p: left out, no $lacks"; continue; }
    for cc in ${COMPILERS:-gcc clang}; do
        build() { $cc -O2 -std=gnu11 -Wall -Wno-unused-function $(sed -n 's|^// flags:||p' $p.c) "$@" $p.c -lm; }
        build -o $OUT/$p; $OUT/$p
        faults=$(cat $p.c $(sed -n 's|^#include "\(.*\)"|\1|p' $p.c) 2> /dev/null | grep -o 'SPOIL([0-9]*)' | tr -dc '0-9\n' | sort -nu); [ -n "$faults" ]
        for n in $faults; do
            build -DFAULT=$n -o $OUT/fault
            if $OUT/fault > /dev/null; then echo "$p: fault $n was not caught"; exit 1; fi
        done
        echo "$p, $cc: right; planted faults caught: $(echo $faults | wc -w)"
        [ $# = 0 ] || for i in $(seq ${RUNS:-9}); do taskset -c $(echo ${CORES:-0} | tr " ," "\n\n" | shuf -n 1) $OUT/$p time | sed "s/^row/$cc/" >> $OUT/rows.txt; done
    done
done
[ $# = 0 ] || { mkdir -p ${RESULTS:-../results}/$1; python3 rows.py $OUT/rows.txt > ${RESULTS:-../results}/$1/methods.csv; }
