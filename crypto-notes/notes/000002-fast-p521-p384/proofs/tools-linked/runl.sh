#!/bin/bash
# runl.sh NAME MAP SEED N [VL] (1: any length): the lines of MAP.map in N states, and the controls (NOCTL=1: none; NOASK=1: without the solver)
cd "$(dirname "$0")"; J=${J:-$(nproc)}; o=out/$1-$2; mkdir -p $o; H="./hw lines${5:-0} $2.map"; seed=$3; u=$2
{ grep -m1 -E 'model name|CPU part' /proc/cpuinfo; grep -m3 -E '^(cpu family|model|stepping|CPU variant|CPU revision)\s' /proc/cpuinfo; uname -r; sha256sum hw $u.bin $u.map; } > $o/cpu.txt
par() { m=$1; n=$2; shift 2; seq 0 $((J - 1)) | xargs -P $J -I@ sh -c "{ echo ==; $H $m $n $seed @ $J $* -- ./$u.bin; } > $o/$m.@ 2>&1"; cat $o/$m.[0-9]* > $o/$m.txt; rm $o/$m.[0-9]*; }
par each $4; [ -n "$NOCTL" ] || { par text 400 $u.mut; par micro 2000; }
[ -n "$NOCTL$NOASK" ] || bash again.sh $o lines${5:-0} $u || exit 1
python3 sum.py $o > $o/sum.txt; [ -n "$NOCTL$NOASK" ] || tail -qn1 $o/ask-* $o/replay-* $o/left-* >> $o/sum.txt; cat $o/sum.txt
