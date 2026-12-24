#!/bin/sh
# run.sh MACHINE: tests the forms, times them, and writes ../results/MACHINE/programs.csv (RESULTS: another place).
# x86-64 Linux. BITS: bits added to the CPU feature word. CORES, PROCESSES, JOBS, WINDOW: see ../turns.sh.
set -eu
cd "$(dirname "$0")"
small=../../../code/small out=${OUT:-../../build/ablations/programs}
mkdir -p $out
${CC:-gcc} -O2 -std=gnu99 -fno-jump-tables -DFIXED= -Wall -Wextra -Wno-unused-function -I$small/c -o $out/programs programs.c \
  $(ls $small/c/*.c | grep -v -E '/(formulas|comb|layouts|curve)\.c') $small/asm/machine_x86_64.S
python3 exceptions.py
$out/programs test ${BITS:-0}
sh ../turns.sh ${RESULTS:-../results}/$1/programs.csv $out/programs time ${BITS:-0}
