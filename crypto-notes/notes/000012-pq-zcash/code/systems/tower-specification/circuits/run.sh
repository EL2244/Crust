#!/bin/bash
# run.sh WORK [STEP ..] : builds in WORK, and writes the .out files. The step lean builds with ../../proof-tower-machine-checks/build.py,
# from MATHLIB (the note's folder lean), with LEAN_FLAGS.
set -e; H=$(cd "$(dirname "$0")"; pwd); T=$H/../../proof-tower-machine-checks; W=$H/../../../shared/wallet-proof
MATHLIB=$(realpath ${MATHLIB:-$H/../../../../lean}); mkdir -p $1; cd "$1"; shift; ulimit -s 1000000
ID=6e3db379c3639f7b7b8b0a3b173306afdcd67c14d6cef2f39a1d5f0ce02c973d # the chain id of the standard parameters
shape() { case $1 in
  V) echo 1,25,10,1,177,1878,13,8;; S) echo 1,25,10,1,187,1985,15,10;; V0) echo 0,20,10,1,76,703,15,8;;
  *) python3 $W/shapes.py $(od -An -tu8 -j16 -N16 $1.circ) margin=8 grind=24 id=$(od -An -tu8 -N8 $1.circ | tr -d ' ') | awk '{print $NF}';; esac; }
for step in ${@:-make calls fill altered proofs lean members}; do case $step in
make) sh $H/make.sh . > $H/make.out;;
calls) for n in S V graded-S graded-V; do echo $n; python3 $H/calls.py $n.txt; done > $H/calls.out;;
fill)
  (cd "$H/.."; cargo build --release -q) || exit 1; bash $H/history/build.sh || exit 1
  [ -x $H/history/bin/history4096 ] || exit 1
  $H/../target/release/payments pay payments=64 > /dev/null
  $H/history/bin/history4096 $ID inputs pay V.vars 64 pay/child.vars > /dev/null
  tail -c +$((8070 * 8 + 1)) pay/s.sig > pay/second.sig
  [ -x ./fill ] && [ -x ./check_table ] && [ -x ./faults ] || { echo "run the make step first" >&2; exit 1; }
  { ./fill S.wit S.tab pay/s.vars pay/s.sig:2; ./check_table S.circ S.tab; ./faults S pay/s.vars pay/s.sig pay/second.sig
    ./fill V.wit V.tab pay/v.vars pay/child.vars; ./check_table V.circ V.tab; ./faults V pay/v.vars pay/child.vars
    ./fill V0.wit V0.tab pay/v.vars; ./check_table V0.circ V0.tab; } > $H/fill.out;;
altered)
  (cd "$H/.."; cargo build --release -q --features graded --bin altered --target-dir target/graded)
  mkdir -p pay-graded; $H/../target/release/altered pay; $H/../target/graded/release/altered pay-graded
  $H/history/bin/history4096 $ID inputs pay/again V.vars $(($(stat -c %s pay/again/reads.index) / 16)) pay/again/child.vars > /dev/null 2>&1 || true # some are false
  python3 $H/altered.py pay pay-graded > $H/altered.out; rm less.* altered.*;;
proofs)
  bash $W/build.sh $PWD/wallet 2> /dev/null || exit 1
  [ -x wallet/emit ] && [ -x wallet/prove ] && [ -x wallet/check ] || exit 1
  for n in S V V0; do
    echo $n $(shape $n); wallet/emit $n.circ $(shape $n) $n.prog $n.exp
    wallet/prove $n.circ $(shape $n) $n.tab 8 $n.rec > $n.log; echo $(($(stat -c %s $n.rec) / 8)) bytes a record; wallet/check $n.prog $n.rec | cut -d' ' -f1 | sort | uniq -c
  done > $H/proofs.out;;
lean)
  python3 $T/build.py $MATHLIB lean $LEAN_FLAGS $T/Circuits.lean $T/Members.lean > /dev/null
  python3 $T/build.py $MATHLIB lean-graded $LEAN_FLAGS --unit shared/recursive-ledger $T/../../short-proofs/graded-tower-seal/proofs/lean/GradedCircuits.lean > /dev/null
  [ -x lean/bin/circuits ] && [ -x lean-graded/bin/gradedcircuits ] && [ -x wallet/emit ] || exit 1
  for n in S V V0 graded-S graded-V graded-W; do
    case $n in graded-*) B=lean-graded/bin/gradedcircuits;; *) B=lean/bin/circuits;; esac
    $B text ${n#graded-} again.txt; cmp again.txt $n.txt
    wallet/emit $n.circ $(shape $n) $n.prog $n.exp > /dev/null
    echo $n: the text is Lean\'s, $($B check ${n#graded-} $n.circ $n.exp $n.adv 2> /dev/null | paste -sd,)
  done > $H/lean.out;;
members)
  [ -x lean/bin/members ] || { echo "run the lean step first" >&2; exit 1; }
  for n in S V; do
    head -c $((8 * $(stat -c %s $n.tab) / 64)) $n.tab > $n.eight
    printf '\1' | dd of=$n.eight bs=1 seek=$((7 * $(stat -c %s $n.tab) / 64 + 24)) conv=notrunc status=none # a false item in the last table
    { echo $n; lean/bin/members $n $n.exp $n.adv $n.eight; } > $n.members &
  done; wait; cat S.members V.members > $H/members.out;;
esac; done
