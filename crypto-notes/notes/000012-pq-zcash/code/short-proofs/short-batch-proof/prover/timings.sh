#!/bin/sh
# timings.sh [WORKDIR] > timings.out : times the long and the short proof on one core, on the same distinct wallet proofs.
# The last figure of each run moves the median to the mean cost of grinding.
s=$(dirname "$0"); w=${1:-$s/work}; mkdir -p $w
b() { p=$1; o=$2; shift 2; sh $s/build.sh $p $w/$o "$@" || exit 1; }
run() { $w/a p $1 $w/$2 ${3:-$((1 << $1))} 7 $w/b | grep -v -e '^level' -e '^pp' -e '^pin' -e '^\[' > $w/log; cat $w/log; $w/a v $1 $w/b | tail -1
  awk -v n=$((1 << $1)) '/^aggregate/ { sub(/.* median /, ""); m = $1 + 0 } /^grinding/ { printf "aggregator at mean grinding: %.3f ms per proof\n", m + ($NF - $6) / n }' $w/log; }
grep -m1 'model name' /proc/cpuinfo
b wallets g; $w/g 4096 1 $w/w12; b wallets g -DHR=24; $w/g 1024 1 $w/w24
echo "== long proof"; b long a; $w/a d $w/w12 1024; run 10 w12; run 8 w12; run 12 w12
b long a -DHR=24; $w/a d $w/w24 1024; run 10 w24
echo "== short proof"; b aggregate a; run 10 w12; run 8 w12
echo "one submission in nine spoiled:"; export SPOIL=9; run 10 w12 1152; unset SPOIL
export ONS=5; b aggregate a -DFB1=6; run 12 w12; b aggregate a -DHR=24; run 10 w24; unset ONS
export ONN=2; echo "== more messages hidden, level 1 pinned"; b aggregate a -DEND=2 -DTRI=2 -DPIN1 -DFB1=7; run 10 w12
echo "== also a third proof"; b aggregate3 a -DEND=2 -DTRI=2 -DPIN1 -DFB1=7; run 10 w12
rm -f "$w/w12" "$w/w24" "${w:?}"/b.* "$w/log"
