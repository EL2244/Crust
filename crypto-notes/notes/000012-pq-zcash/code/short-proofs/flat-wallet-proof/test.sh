#!/bin/bash
# test.sh one-tree|dials|three-trees|multiplier : honest proofs, layout checker, byte flips, cheating provers and the checks that refuse them, on sample circuits -> work/. A cheat code that is a multiple of 11 also adjusts the helpers; a number after a dot is the mask X of three-trees/prover.cpp. Negative codes keep the witness and break a step of the hashing.
# The last lines run batch/lanes.cpp on the verifier's program, whole and with one kind of row left out.
cd "$(dirname "$0")"; SC="python3 ../../shared/flat-proof/sample_circuit.py"; ulimit -s 65536; export OMP_NUM_THREADS=${OMP_NUM_THREADS:-1} OMP_STACKSIZE=64M; B=bin/$1; [ -x $B/prover_test ] || { echo "run build.sh first" >&2; exit 1; }; T=work/$1; mkdir -p $T; n=4
row(){ grep "^$2 " $1/shapes.txt | cut -d' ' -f2; }; K=layout_check.py; P=prover; C=$T/c; W=$T/w
H="1:adder-sum 2:output-word 3:round-message 4:degree 5:statement 6:false-witness,h-adjusted 7:false-witness 8:rider 9:sent-byte 10:false-sample 11:false-witness,h,helpers-adjusted"; N="-1:key -2:no-grinding -3:sent-state -4:sibling"; M="0 1 2 3"
case $1 in
one-tree) S=$(row $1 calls228-16748); K=$1/$K; $SC 48 8 0 $n $C $W; M="0 1 2"; H="$H $N -5:sample-in-L"; export ORACLE=$T/oracle;;
multiplier) S=$(row $1 calls228-21364); K=one-tree/$K; $SC 48 8 0 $n $C $W; M="0 1 2"; H="${H/false-sample/false-response} 12:false-witness,h,second-polynomial-adjusted $N";;
dials) S=$(row $1 calls228-16165); $SC 52 8 0 $n $C $W; H="$H 12:false-gate 13:bit-view 14:false-bit $N";;
three-trees) S=$(row $1 product-35692); P=prover_seeded; $SC 48 8 0 $n $T/ca $T/wa; $SC 40 10 0 $n $T/cb $T/wb 2; python3 $1/product.py $T/ca $T/cb 11 $C $T/wa $T/wb $W; H="$H 12:key 13:sample-A 14:sample-B 15:degree-A 16:degree-B 17:false-witness,both-h-adjusted 18:test-row 19:sample-in-A-only 20:inverse-hint 21:paths-swapped 22:sample,helpers-adjusted 23:no-grinding 24:sent-state 33:test-row,helpers-adjusted 25.3:false-witness,h,test-row-adjusted 25.7:false-witness,h,test-row,helper-values-adjusted 25.15:false-witness,both-h,test-row,helper-values-adjusted 25.17:false-witness,h,inverse-hint-adjusted 4.32:degree,longer-test-row 26.64:tags-swapped -4:sibling";;
esac
echo shape $S; $B/prover_test $C $S $W $n $T/proofs > /dev/null; $B/$P $C $S $W $n $T/release | head -1 | grep -o 'NB.* wire [0-9]*'
XDUMP=$T/dump DEFS=$T/defs $B/verifier $C $S $T/proofs 1 8 $T/prog | grep -o 'false rows.* wires [0-9]*'
for m in $M; do echo "layout check, mutant $m:" $(python3 $K $C $T/dump $T/defs $(echo $S | cut -d, -f8) $m | head -1 | cut -d' ' -f2-); done
G=$T/prog; [ $1 = three-trees ] && { $B/check $G - | cut -d' ' -f2 > $T/pin; G="$G $(cat $T/pin)"; }
$B/check $G t $T/release 1 | cut -d';' -f1,2; $B/check $G f $T/proofs 0 0 37 | tail -1 | cut -d';' -f1
[ $1 != three-trees ] || echo "product shape on another file:" $($B/prover_test $T/ca $S $T/wa 1 $T/o | tail -1)
echo "cheat: records accepted, checks that refuse the others"
for g in $H; do h=${g%:*}; x=$h.0; x=${x#*.}; CHEAT=${h%.*} X=${x%.*} STEP=40 $B/prover_test $C $S $W $n $T/c$h > /dev/null; for i in $(seq 0 $((n-1))); do $B/verifier_test $C $S $T/c$h $i 8; done > $T/o
  echo "${g#*:}: $(grep -c 'false rows 0;' $T/o) of $n," $(grep '^row false' $T/o | sed 's/row false: //; s/ [0-9a-f]*$//' | sort -u | paste -sd,); done
echo "whole program: $(for i in 0 1 2 3; do $B/lanes $T/prog $T/proofs $i; done | sort -u | paste -sd'|')"
for x in public filler tag path hint inverse; do SKIP=$x $B/verifier_test $C $S $T/proofs 1 8 $T/skip > /dev/null; echo "without $x: $($B/lanes $T/skip $T/proofs 1 | cut -d';' -f1,2)"; done
$B/lanes $T/prog $T/proofs 1 $T/skip > /dev/null; echo "without fixed rows: $($B/lanes $T/skip $T/proofs 1 | cut -d';' -f1,2)"
