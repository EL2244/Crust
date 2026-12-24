#!/bin/bash
# Cuts the routine out of the text that Small/X86/text.py writes, and rewrites times/ and the modules; then run tools-kernel/intree.py.
# symx, absx and stagex are on PATH.  tools/places.txt has the places of the chain's values (chain521.place in gen/slope521.go).
set -e; M=$(realpath ${MACHINE:-$(dirname "$0")/../../Small/X86/machine.S}); cd "$(dirname "$0")"; rm -f {Code,Stages,Flat,Whole,Glue,Times}*.lean; for m in Flat Whole Glue Times; do cp $m.lean.in $m.lean; done
cd tools; export ARITH_SIGNED=1 PYTHONDONTWRITEBYTECODE=1
W=${WORK:-$(mktemp -d)} F=../times.S; python3 ../../cut.py $M Lfastp521avx2_times $F 21952
python3 jobs.py $F > $W/jobs; symx $W/jobs $W/m $F > /dev/null
python3 outline.py $W/m $W/o lmul lsqr start resume turn turn2 turn3 turn4 last > /dev/null
A=$(python3 forms.py $W/m.con lmul); G=$(python3 forms.py $W/m.con lsqr); D=$(grep -o '^fn [0-9]* dsq[0-9]' $W/o.cut | cut -d' ' -f3)
N="lmul@$A@ imul@$A@ lsqr@$G@ isqr@$G@ $(for d in $D; do echo $d@0*18@; done) start resume turn turn2:turn turn3:turn turn4:turn last add tail qmul qsqr words0@1*72@0*36 words1@1*72@0*36"
rm -rf $W/a.given $W/c; absx $W/o.fn $W/a $N > /dev/null; python3 ../../../Cores/P521Avx2/tools/unify.py $W/o.fn $W/a lmul =core > /dev/null
python3 unify.py $W/o.fn $W/a core lmul,lsqr,imul,isqr,$(echo $D | tr ' ' ,) start,resume,turn,last,add,tail; absx $W/o.fn $W/a $N =A_2 > /dev/null
python3 chain.py $W > $W/chain.log; python3 parts.py $W > $W/parts.log; python3 emit.py $W; [ -n "$WORK" ] || rm -r $W
