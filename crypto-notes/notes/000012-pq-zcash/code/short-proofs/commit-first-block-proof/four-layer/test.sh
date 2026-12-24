#!/bin/bash
# test.sh : honest proofs, a replay of their hash calls, the layout checker, a flip in every byte and cheating provers, on a
# small circuit and a small uncertified shape (after build.sh)
cd "$(dirname "$0")/.."; ulimit -s 65536; export OMP_STACKSIZE=64M TOY=1
B=bin/four-layer; W=bin/run-four-layer; [ -x $B/check_test ] || { echo "run build.sh first" >&2; exit 1; }; mkdir -p $W; n=4; S=4,6,2883,15,60,700,10,65,4,7,1,0,0,0,7:1,1,0,9,3
python3 ../../shared/flat-proof/sample_circuit.py 30 65 3 $n $W/c $W/w
$B/prover_test $W/c $S $W/w $n $W/proofs > /dev/null; $B/prover_test $W/c $S $W/w $n $W/again > /dev/null
cmp -s $W/proofs $W/again && echo "two runs give the same bytes"
XDUMP=$W/layout DEFS=$W/hints $B/verifier_test $W/c $S $W/proofs 1 8 $W/program | grep -o 'false rows [0-9]*'
echo "replay: $(python3 four-layer/replay.py $W/c $W/layout $S $W/proofs $W/program)"
for m in 0 1 2 3; do
  echo "layout check, mutant $m:" $(python3 ../flat-wallet-proof/layout_check.py $W/c $W/layout $W/hints 65,3 $m | head -1 | grep -o 'FAULTS.*')
done
echo "layout check, other rank:" $(python3 ../flat-wallet-proof/layout_check.py $W/c $W/layout $W/hints 65,2 0 | head -1 | grep -o 'FAULTS.*')
echo "the plain check on this shape: $($B/check $W/program t $W/proofs 1)"
$B/check_test $W/program t $W/proofs 1 | cut -d';' -f1,2
$B/check_test $W/program f $W/proofs 0 | tail -1 | cut -d'(' -f1
records() { for i in $(seq 0 $((n - 1))); do $B/verifier_test $W/c $S $W/cheat $i 8 $W/unused; done; }
wires() { # the wires accepted under the program $1
  for i in $(seq 0 $((n - 1))); do $B/check_test $1 w $W/cheat $i $W/wire; $B/check_test $1 c $W/wire; done | grep -c '^accept'
}
skips=("claim on h" "row z" final root grind)
for i in ${!skips[@]}; do SKIP=${skips[i]} $B/verifier_test $W/c $S /dev/null 0 8 $W/program$i > /dev/null; done
echo "cheat: records, wires accepted; checks that refuse the records; records/wires accepted without the check on h, row z, final, root, grind"
for g in CHEAT={0:honest,1:adder-sum,2:output-word,3:round-message,4:degree,5:statement,6:false-witness+h,7:false-witness,8:rider,9:sent-byte} \
         CHEAT={10:false-sample,11:false-witness+h+helpers,12:false-gate,13:bit-view,14:false-bit} STATE=1:sent-state NOGRIND=1:no-grinding; do
  env ${g%:*} STEP=40 $B/prover_test $W/c $S $W/w $n $W/cheat > /dev/null
  records > $W/log
  echo "${g#*:}: $(grep -c 'false rows 0;' $W/log) $(wires $W/program) of $n;" \
    $(grep '^row false' $W/log | sed 's/row false: //; s/ [0-9a-f]*$//' | sort -u | paste -sd, | sed 's/^$/none/')";" \
    $(for i in ${!skips[@]}; do echo $(SKIP=${skips[i]} records | grep -c 'false rows 0;')/$(wires $W/program$i); done)
done
