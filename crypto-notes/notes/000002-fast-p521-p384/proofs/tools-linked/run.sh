#!/bin/bash
# run.sh NAME SEED N_EACH N_WHOLE: all tests of Go's assembly routines on this processor (NOCTL=1: without the controls); out/NAME/*.txt
cd "$(dirname "$0")"; [ $(uname -m) = aarch64 ] && u=neon || u=${U:-ifma}; J=${J:-$(nproc)}; o=out/$1; mkdir -p $o; H="./hw $u.S $u.map"; seed=$2
{ grep -m1 -E 'model name|CPU part' /proc/cpuinfo; grep -m3 -E '^(cpu family|model|stepping|CPU variant|CPU revision)\s' /proc/cpuinfo; uname -r; sha256sum hw $u.bin $u.S; } > $o/cpu.txt
par() { m=$1; n=$2; shift 2; seq 0 $((J - 1)) | xargs -P $J -I@ sh -c "{ echo ==; $H $m $n $seed @ $J $* -- ./$u.bin; } > $o/$m.@ 2>&1"; cat $o/$m.[0-9]* > $o/$m.txt; rm $o/$m.[0-9]*; }
par each $3; [ -n "$NOCTL" ] || { par text 400 $u.mut; par micro 4000; }
seq 1 $J | xargs -P $J -I@ sh -c "{ echo ==; $H whole $4 $seed@ -- ./$u.bin; } > $o/whole.@ 2>&1; { echo ==; $H native $4 9$seed@ -- ./$u.bin; } > $o/native.@ 2>&1; [ -n \"$NOCTL\" ] || for m in seeded stores; do { echo ==; $H \$m 60 $seed@ -- ./$u.bin && echo ended; } > $o/\$m.@ 2>&1; done"; for m in whole native $([ -n "$NOCTL" ] || echo seeded stores); do cat $o/$m.[0-9]* > $o/$m.txt; rm $o/$m.[0-9]*; done
[ $u != neon ] && $H sweep -- ./$u.bin > $o/sweep.txt 2>&1 &
[ $u = neon ] && $H tagged 200 $seed 0 1 -- ./$u.bin > $o/tagged.txt 2>&1 &
bash real.sh $1; wait
$H rows ${ROWS:-1} $seed -- ./$u.bin > rows.$1
[ -n "$NOCTL" ] || bash again.sh $o $u.S $u || exit 1
python3 sum.py $o > $o/sum.txt; tail -qn1 $o/ask-* $o/replay-* $o/left-* >> $o/sum.txt 2> /dev/null; cat $o/sum.txt
