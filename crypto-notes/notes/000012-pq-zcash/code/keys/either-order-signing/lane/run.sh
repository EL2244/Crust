#!/bin/bash
# run.sh WORK [time] : tests the lane alone, in a batch and under a top, for both schemes. Output: lane.out, or times.out
# WORK holds the tower's files, payments and records, as systems/tower-specification/proofs makes them.
# The even half of a slot holds a value proof from the records, and the odd half a sample group's link and rows.
# TIMED is put before each timed command.
set -eo pipefail; F=$(realpath $1/files); P=$(realpath $1/payments); R=$(realpath $1/records); cd "$(dirname "$0")"; H=$PWD; B=$H/../../../shared/wallet-proof/batch/bin
T=$H/../../../short-proofs/short-tower-block/bin/block-proof; W=$H/../link/work; ulimit -s 65536; export OMP_NUM_THREADS=1
[ -f bin/slot_sample ] || bash slot.sh build; [ -f bin/prove-many ] || bash build.sh; [ -f $T ] || bash $(dirname $T)/../build.sh block-proof
for s in one many; do
  mkdir -p $H/work/$s; cd "$H/work/$s"; [ -f pairs ] && continue
  $H/bin/slot_program $s $W/$s.prog slot > /dev/null; python3 $H/files.py $F slot . > files.log
  for i in 0 1 2 3 4 5 6 7; do $H/bin/slot_sample $s $W/$s 128 links.$i rows.$i $i > /dev/null & done; wait
  cat links.? > links; cat rows.? > rows; $H/bin/slot_records $s slot links rows odd > /dev/null
  python3 $H/blocks.py even $F $R; $B/union pair V.prog S.prog even odd pairs > /dev/null
done
tops() { python3 $H/blocks.py cells $P batch $*; for n in $*; do $TIMED $T prove . statement.$n top.$n $(yes batch.cells | head -$(((n + 1023) / 1024))); $TIMED $T verify . statement.$n top.$n 51; done; }
if [ "$2" = time ]; then
  mkdir -p $H/work/hash; cd "$H/work/hash"; cp $F/* .; head -c $((1024 * $(od -An -tu4 -j12 -N4 union.prog))) $R > pairs
  three() { sort -n | awk '{ v[NR] = $1 } END { printf "%s, %s, %s", v[1], v[int((NR + 1) / 2)], v[NR] }'; }
  {
  grep -m1 'model name' /proc/cpuinfo; echo "One core. Least, median and greatest of five runs; a run of the batch prover is the median of three proofs, and a run of the check that of 51."
  for i in 1 2 3 4 5; do for s in hash one many; do
    cd "$H/work/$s"; [ $i = 1 ] && rm -f log; m=${s/one/}
    if [ $s = hash ]; then $TIMED $B/prove batch.kf pairs batch 3; else $TIMED $H/bin/prove${m:+-$m} top batch.kf pairs batch 3; fi >> log 2>&1; tops 128 1024 4096 >> log 2>&1
  done; done
  for s in hash one many; do
    cd "$H/work/$s"; echo "== $s"; echo "batch, ms a group: $(grep -o '[0-9.]* ms a slot' log | three)"
    [ $s = hash ] || echo "of which the lane: $(grep -o 'the lane .*' log | cut -d' ' -f3 | three)"
    for n in 128 1024 4096; do x() { grep -A2 "items $((2 * n)) " log | grep -o "$1" | grep -o '[0-9.]*' | three; }
      echo "top for $n groups: bytes $(x '[0-9]* bytes'); ms to prove $(x 'bytes, [0-9]*'); ms to check $(x 'accepted, [0-9.]*')"; done
  done
  } | tee $H/times.out; exit
fi
for s in one many; do
  cd "$H/work/$s"; m=${s/one/}; m=${m:+-$m}
  bad() { "$@" > /dev/null 2>&1; $B/check batch.kf ${PG:-batch.pg} bad | cut -d: -f1; }
  echo "==== $s"
  for f in plain top; do $H/bin/alone$m $f 7 test 2> /dev/null; done
  echo "== circuit file"; grep -o '^calls.*slots [0-9]*\|^tiles [0-9]* of [0-9]*\|top.prog: calls.* slots [0-9]*\|lane: .*\|^levels [0-9].*' files.log
  echo "== batch of 1,024 groups"; $H/bin/prove$m top batch.kf pairs batch 2> /dev/null; $H/bin/compile$m batch.kf batch.pg > /dev/null; $B/check batch.kf batch.pg batch 50
  echo "a false power: $(FORGE=500 bad $H/bin/prove_test$m top batch.kf pairs bad)"
  [ $s = one ] && words="3:z 600:u 1210:w1 1400:t1 1650:c" || words="3:z1 700:rho 1200:w1 1400:t1 1662:z0 1700:s 1816:n"
  for w in $words; do echo "a lane word of ${w#*:} changed for the lane alone: $(WORD=${w%:*} bad $H/bin/prove_test$m top batch.kf pairs bad)"; done
  python3 $H/blocks.py spoil pairs bad.pairs 12000; SKIP=round $H/bin/compile_test$m batch.kf control.pg > /dev/null
  echo "a coefficient of a signature changed in a record: $(bad $H/bin/prove$m top batch.kf bad.pairs bad); without the lane's check on its rounds: $(PG=control.pg bad true)"
  echo "== block proofs"; tops 128 1024 4096 | grep -o '^format.* bytes\|^accepted'
  [ $s = one ] || continue
  echo "== a value proof with a changed byte, admission off"; python3 $H/blocks.py spoil pairs bad.pairs 100000
  echo "whole slot: $(NOADM=1 bad $H/bin/prove_test top batch.kf bad.pairs bad)"
  mkdir -p cut; CUT=1 python3 $H/files.py $F slot cut > /dev/null; cd cut; $H/bin/compile batch.kf batch.pg > /dev/null
  echo "even half cut to one constraint: $(NOADM=1 bad $H/bin/prove_test top batch.kf ../bad.pairs bad)"
done | tee $H/lane.out
