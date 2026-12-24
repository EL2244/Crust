#!/bin/sh
# run.sh MACHINE [test] [time]: writes ../results/MACHINE/multiples.csv.  Linux on x86-64 or AArch64, gcc.
# OUT: work directory; CORES, PROCESSES, JOBS, WINDOW: see ../turns.sh.
set -eu
cd "$(dirname "$0")"
m=$1; shift; [ $# -gt 0 ] || set -- test time
S=../../../code/small O=${OUT:-../../build/ablations/multiples}; mkdir -p $O
python3 lists.py > $O/lists.h
for step; do
    gcc -O2 -std=gnu99 -fno-jump-tables -Wall -Wextra -Wno-unused-function -DFIXED= -I$O -I$S/c -o $O/$step $step.c \
        $(ls $S/c/*.c | grep -v curve.c) $S/asm/machine_$(uname -m).S
    if [ $step = test ]; then $O/test; else sh ../turns.sh ${RESULTS:-../results}/$m/multiples.csv $O/time; fi
done
