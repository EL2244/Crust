#!/bin/sh
# run.sh MACHINE [test] [steps] [time]: writes ../results/MACHINE/double-base.csv.  Linux on x86-64 or AArch64, gcc, objdump.
# OUT: work directory; BITS: added to the CPU feature word; CORES, PROCESSES, JOBS, WINDOW: see ../turns.sh.
set -eu
cd "$(dirname "$0")"
m=$1; shift; [ $# -gt 0 ] || set -- test steps time
S=../../../code/small O=${OUT:-../../build/ablations/double-base}; mkdir -p $O
build() { o=$1; shift; gcc -O2 -std=gnu99 -fno-jump-tables -Wall -Wextra -Wno-unused-function -I$S/c -o $O/$o "$@" \
    $(ls $S/c/*.c | grep -v curve.c) $S/asm/machine_$(uname -m).S; }
for step; do case $step in
test)
    build test -DFIXED= test.c
    $O/test
    LIST=1 $O/test 1 1 > $O/list; python3 agree.py < $O/list ;;
steps)
    for join in COMPLETE UNIFIED; do
        build steps -DADDITION=$join -no-pie -Wl,--wrap=memcpy,--wrap=memmove,--wrap=memset,-z,now steps.c $S/tests/step_test.c
        $O/steps 1
    done ;;
time)
    build time time.c
    sh ../turns.sh ${RESULTS:-../results}/$m/double-base.csv $O/time ${BITS:-0} ;;
esac; done
