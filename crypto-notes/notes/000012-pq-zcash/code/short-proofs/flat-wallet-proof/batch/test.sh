#!/bin/bash
# test.sh one-tree|dials|three-trees : a batch of 64 slots from wires (copies of the four records of ../test.sh; 'distinct' counts wires), checked by its compiled verifier; cheating leaves with admission on and off, cheating wires among honest ones, cheating batch provers, byte flips at admission, and the bulk check on honest, cheating and flipped wires. Run ../test.sh and ../build.sh batch first.
cd "$(dirname "$0")/../work/$1" || exit; ulimit -s 65536; export OMP_NUM_THREADS=1 KEEP=1; B=../../bin/${OUT:-batch}; H="(1,16,14,13)(4,1,14,11)(4,3,14,11)"; R="$B/prover prog"
C="1:adder-sum 2:output-word 4:degree 5:statement 8:rider 10:false-sample"; export PIN=-; G=prog
[ $1 = three-trees ] && { PIN=$(cat pin); G="prog $PIN"; C="$C 12:key 13:sample-A 14:sample-B 15:degree-A 16:degree-B 18:test-row 19:sample-in-A-only 20:inverse-hint 21:paths-swapped 23:no-grinding 24:sent-state 25.15:false-witness,both-h,test-row,helper-values-adjusted 26.64:tags-swapped"; }
printf "net 1\nbranch 1\n" > reg.txt; WIRE=1 $R proofs 6 "$H" n 1 | tail -1 | grep -o 'n 64.*dropped [0-9]*\|[0-9]* B' | paste -sd' '
echo leaf $($B/check f n.kf) >> reg.txt; $B/compile n.kf n.pg > /dev/null; echo check $($B/check d n.pg) >> reg.txt; $B/check v n.kf n.pg n 100
L=$(( ($(stat -c %s proofs)-48)/4 )); for g in $C; do c=${g%:*}; (head -c $((48+L*3)) proofs; tail -c +49 c$c | head -c $L; tail -c +49 proofs) > m
  echo -n "${g#*:}: admission $($R m 6 "$H" a 1 0 8 | grep -o 'dropped [0-9]*'), $($B/check v n.kf n.pg a); off: "; NOADM=1 $R m 6 "$H" b 1 0 8 > /dev/null; $B/check v n.kf n.pg b; done
for g in $C; do (head -c $((48+L*3)) proofs; tail -c +49 c${g%:*} | head -c $L; tail -c +49 proofs) > m; echo "${g#*:}, 3 of 20 wires: $(WIRE=1 $R m 6 "$H" a 2 0 20 | grep -o 'live.*dropped [0-9]*')"; done
NOADM=1 KB=1 $R m 6 "$H" b 1 0 8 > /dev/null; echo false-leaf,claim-adjusted: $($B/check v n.kf n.pg b); KB=2 $R proofs 6 "$H" b 1 > /dev/null; echo closing-values-shifted,sum-kept: $($B/check v n.kf n.pg b)
for g in 0:false-lane,later-values-follow 1:false-lane,output-follows; do NOADM=1 FL=1000,3,5,${g%:*} $R proofs 6 "$H" b 1 > /dev/null; echo ${g#*:}: $($B/check v n.kf n.pg b); done
# one false row: a word of a statement, or a constant lane of the last call (one tree only). Each passes once the program lacks that row
P="0 3"; [ $1 = three-trees ] && P="0 3 4 7"; for i in $P; do PUB=$i $R proofs 6 "$H" b 1 > /dev/null; echo "public word $i changed: $($B/check v n.kf n.pg b)"; done
[ $1 = three-trees ] || echo "constant lane changed: admission $(TIE=1 $R proofs 6 "$H" b 1 | grep -o 'dropped [0-9]*'), $($B/check v n.kf n.pg b)"
without(){ cp reg.txt reg.keep; printf "net 1\nbranch 1\n" > reg.txt; env $2 $B/prover skip proofs 6 "$H" s 1 > /dev/null; echo leaf $($B/check f s.kf) >> reg.txt; $B/compile s.kf s.pg > /dev/null; echo check $($B/check d s.pg) >> reg.txt
  echo "the same, program without $1: $($B/check v s.kf s.pg s)"; mv reg.keep reg.txt; }
[ $1 = three-trees ] || { ../../bin/$1/lanes prog proofs 1 skip > /dev/null; without "fixed rows" TIE=1; }
SKIP=public ../../bin/$1/verifier_test c $(head -1 ../../$1/test.out | cut -d' ' -f2) proofs 1 8 skip > /dev/null; without "the rows for public words" PUB=3
(cat proofs; tail -c +49 proofs) > m; FLIP=0 $R m 6 "$H" b 1 | tail -1
# the bulk check: wires come from the lone check's encoder, and its verdicts are compared with the lone check's
wires(){ for i in 0 1 2 3; do ../../bin/$1/check $G w $2 $i w$i; done; cat w0 w1 w2 w3; }
wires $1 proofs > hw; $B/bulk prog $PIN hw r | tail -1 | cut -d'|' -f1; echo "bulk check, records equal: $(cmp -s r proofs && echo yes || echo no)"
for g in $C; do (cat hw; wires $1 c${g%:*}) > m; $B/bulk prog $PIN m r v > /dev/null; echo "bulk check, ${g#*:}: verdicts of 4 honest and 4 cheating wires $(od -An -tu1 v | tr -d ' ')"; done
python3 ../../batch/flips.py hw 4 37 m; $B/bulk prog $PIN m r v > /dev/null; python3 ../../batch/flips.py v m ../../bin/$1/check $G
