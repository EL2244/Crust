#!/bin/sh
# run.sh MACHINE [PROGRAM]..: tests and times the programs, and writes ../results/MACHINE/PROGRAM.csv.
# CORES, PROCESSES, JOBS: see ../turns.sh; BITS, ONLY: see race.h.
set -eu
cd "$(dirname "$0")"
small=../../../code/small out=${OUT:-../../build/ablations/verification} result=${RESULTS:-../results}/$1
shift; [ $# -gt 0 ] || set -- further chosen chains schnorr roots
flags="-O2 -std=gnu99 -fno-jump-tables -Wall -Wextra -Wno-unused-function -I$small/c" assembly=$small/asm/machine_$(uname -m).S
mkdir -p $out
for p; do
  case $p in
  schnorr) make -s -C ../../../examples/schnorr OUT=$(realpath $out) $(realpath $out)/schnorr;;
  roots) ${CC:-clang} $flags -o $out/$p $p.c $small/c/*.c $assembly;;
  *) ${CC:-gcc} $flags -o $out/$p $p.c $(ls $small/c/*.c | grep -v /curve.c) $assembly;; # these include curve.c
  esac
  $out/$p test
  ROUNDS=${ROUNDS:-40} sh ../turns.sh $result/$p.csv $out/$p time
done
