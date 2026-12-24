#!/bin/bash
# run.sh : honest and false witnesses at K = 128, a ring of three groups, the edge of the fit at K = 64 to 512, spread births at K = 64; times go to stderr
cd "$(dirname "$0")"; T=$(mktemp -d) || exit; ulimit -s 262144
r(){ [ -f $T/h$K ] || bash ../../../shared/group-proof/build.sh $T/h$K -DKS=$K -DFL_=20 || exit 1; [ -x $T/h$K ] || exit 1; echo -n "K $K e $2 real $3 births $4 $5 $6: "; env $6 python3 generate.py $K $T/d $1 2 $2 $P 1 $3 $4 $5; $T/h$K $T/d.stm $T/d.wit; }
K=128 P=0
echo honest; r 1 200 3 100 150; r 2 200 3 72 199; r 3 256 1 0 0; r 4 256 2 0 3; r 5 200 3 5 200; r 6 200 3 201 71; r 7 100 3 0 99; r 8 128 3 0 0; r 9 129 3 1 128; r 10 200 0 0 0
echo false; r 1 200 3 5 150; r 2 200 3 71 71; r 3 256 1 0 0 BAD=1; r 4 200 3 100 150 BAD=1; r 5 200 3 5 200 BAD=2; r 6 200 3 100 150 BAD=3
for f in 1 72 73 128 129 200; do r 7 200 1 0 0 SPENT=$f; done; r 7 200 1 0 0 "SPENT=10 BAD=1"; r 8 200 1 100 0 "SPENT=129 BAD=3"
echo ring; for g in 0 1 2; do G=$g python3 generate.py 128 $T/d 3 5 250 0 2 21 0 250 200 250 7; $T/h128 $T/d.stm $T/d.wit; done
echo "edges: two fit, one does not"; P=1; for K in 64 128 256 512; do e=$((K>511?1022:2*K)); r 1 $e 1 0 0; r 1 $e 3 $((e-K)) $((e-1)); r 1 $e 3 $((e-K-1)) $((e-1)); done
K=64 P=0 n=0 b=0; for s in $(seq 40); do e=$((s*37%128+1)); x=$((s*s*11%(e+1))); y=$((s*s*s*7%(e+1))); o=$(r $s $e 3 $x $y | grep -c 'proved 1, accepted 1'); m=$((x<y?x:y)); M=$((x<y?y:x)); n=$((n+o)); [ $o = $((e-m<=64||M>=e)) ] || b=$((b+1)); done
echo "spread births at K 64: proved $n of 40, verdicts off the fit rule $b"; rm -r "$T"
