#!/bin/sh
# run.sh MACHINE [build] [time]: writes ../results/MACHINE/shapes.csv (RESULTS: another place). x86-64 Linux with IFMA, gcc and Go.
# If there is orders/MACHINE.txt (search.sh), the layouts on P-384 are timed in those orders too.
# OUT: work directory; CORES, PROCESSES, JOBS: see ../turns.sh; BITS: see shapes.c.
set -eu
cd "$(dirname "$0")"
m=$1; shift; [ $# -gt 0 ] || set -- build time
O=${OUT:-../../build/ablations/shapes} R=${RESULTS:-../results}/$m
link() { gcc -O2 -std=gnu99 -Wall -Wno-unused-function -fno-jump-tables -no-pie -I$O/small/c -I$O/small/asm -o $O/$1 shapes.c $(ls $O/small/c/*.c | grep -v curve.c) $2 ${3:-}; }
# build NAME: the program and its stamped form, from the generator as it stands in the copy
build() {
    (cd $O/small; mkdir $1; ARCH=x86_64 go run ./gen $1)
    python3 stamps.py < $O/small/$1/machine_x86_64.S > $O/$1-stamped.S
    link $1 $O/small/$1/machine_x86_64.S; link $1-stamped $O/$1-stamped.S -DSTAMPS
    special=$(sed -n 's/.*exceptional scalar \([0-9a-f]*\).*/\1/p' $O/$1-stamped.S)
}
timed() { sh ../turns.sh $O/$1.csv $O/$1 time ${2:-}; sh ../turns.sh $O/$1-stamped.csv $O/$1-stamped time ${2:-}; }
for step; do case $step in
build)
    rm -rf "${O:?}/small"; mkdir -p $O; cp -r ../../../code/small $O/small
    patch -s -d $O/small -p1 < routine.patch; cp shapes.go $O/small/gen
    build stored; $O/stored test $special; $O/stored-stamped test $special > /dev/null
    echo "with the exceptional scalars left alone, four forms have to fail:"
    (export SPOIL=1; build spoilt); failed=0; $O/spoilt test $special || failed=$?; [ $failed = 4 ]
    if [ -f orders/$m.txt ]; then
        grep -v -E '^times384(plane|double|add) ' ../../../code/small/gen/orders.txt | cat - orders/$m.txt > $O/small/gen/orders.txt
        build searched; $O/searched test $special
    fi ;;
time)
    timed stored; [ ! -f $O/searched ] || timed searched 4
    mkdir -p $R; python3 rows.py $O/stored.csv $O/stored-stamped.csv $([ ! -f $O/searched ] || echo $O/searched.csv $O/searched-stamped.csv) > $R/shapes.csv
    [ $m != ice-lake ] || [ -n "${RESULTS:-}" ] || python3 prices.py $R/shapes.csv > ../../../writeup/arguments/shapes/prices.csv ;;
esac; done
