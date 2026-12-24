#!/bin/sh
# run.sh MACHINE: tests the forms and writes ../results/MACHINE/divsteps.csv (RESULTS names another folder). One process times on the
# cores of CORES. Orders are searched, on each of CORES, unless orders/MACHINE.json has them. ADD: bits to add to the answer of fastp_cpu.
# Needs x86-64 with IFMA, cc, binutils, python3, and Go for the generator.
set -eu
cd "$(dirname "$0")"
S=../../../code/small OUT=${OUT:-../../build/ablations/divsteps} R=${RESULTS:-../results}/$1 RUNS=${RUNS:-5}
mkdir -p $OUT/plain $R orders; OUT=$(cd $OUT && pwd)
export PLAIN_TEXT=$OUT/plain/machine_x86_64.S
[ -f $PLAIN_TEXT ] || (cd $S && ARCH=x86_64 PLAIN=1 go run ./gen $OUT/plain)
cc -O2 -std=gnu99 -DFIXED= -DMORE=${ADD:-0} -I$S/c -r -o $OUT/time.o time.c $(ls $S/c/*.c | grep -v curve.c)
build() { cc -I$S/asm -Wa,-I$S/asm -o $OUT/time $OUT/time.o $1; }
timed() { for i in $(seq $RUNS); do taskset -c $CORE $OUT/time $1 > $OUT/one.txt || { cat $OUT/one.txt; exit 1; }; sed "$2" $OUT/one.txt >> $OUT/times.txt; done; }
: ${CORES:=0}; CORE=$(echo $CORES | tr ' ' ,)
build $S/asm/machine_x86_64.S
[ "$(lscpu | sed -n 's/^Thread(s) per core: *//p')" = 1 ] || export WINDOW=$(taskset -c $CORE $OUT/time window)
O=orders/$1.json; [ -f $O ] || taskset -c $CORE python3 forms.py search $O $OUT
grep -q moved $O || python3 forms.py climb $O $OUT "$(echo $CORES | tr , ' ')"
for i in $(seq $RUNS); do taskset -c $CORE python3 forms.py steps $O $OUT; done > $OUT/steps.txt
: > $OUT/times.txt; timed backends ""
build $PLAIN_TEXT; timed units "s/^/plain-/"
form() { python3 forms.py inversion $O $1 $2 $OUT/form.S; build $OUT/form.S; timed $1 "s/^$1/$1:$2/"; }
form code 0; form code-bare 0
for f in byte word half flag; do for order in 0 1 2 3 4 5 6 7 8; do form $f $order; form $f-bare $order; done; done
if grep wrong $OUT/times.txt; then exit 1; fi
python3 rows.py $OUT/steps.txt $OUT/times.txt > $R/divsteps.csv
