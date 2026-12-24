#!/bin/sh
# run.sh MACHINE: tests the programs, times them, and writes ../results/MACHINE/eight.csv. BITS: see eight.c; the rest: ../turns.sh.
set -eu
cd "$(dirname "$0")"
small=../../../code/small out=${OUT:-../../build/ablations/eight}
mkdir -p $out
${CC:-gcc} -O2 -std=gnu99 -fno-jump-tables -DFIXED= -Wall -Wno-unused-function -I$small/c -o $out/eight eight.c \
  $(ls $small/c/*.c | grep -v /curve.c) $small/asm/machine_$(uname -m).S
$out/eight test ${BITS:-0}
sh ../turns.sh ${RESULTS:-../results}/$1/eight.csv $out/eight time ${BITS:-0}
