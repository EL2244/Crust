#!/bin/sh
# run.sh [WORKDIR] > run.out : builds every configuration, and prints byte counts, call counts and test results.
s=$(dirname "$0"); w=${1:-$s/work}; mkdir -p $w; np=${JOBS:-$(nproc)}
b() { p=$1; o=$2; shift 2; sh $s/build.sh $p $w/$o "$@" || exit 1; }
t() { sed 's/ | .*//; /^grinding/d'; }
both() { $w/a p $1 $w/$2 $((1 << $1)) 1 $w/b | t; $w/a v $1 $w/b | t | tail -1; }
more="-DEND=2 -DTRI=2"; pin="-DPIN1 -DFB1=7"
b wallets g; $w/g 4096 1 $w/w12 0 $np | t; b wallets g24 -DHR=24; $w/g24 1024 1 $w/w24 0 $np | t
echo "== Sections C and D, wallet to validator"
b aggregate a; both 10 w12
b aggregate a -DHR=24; export ONS=5; both 10 w24
b aggregate a -DFB1=6; both 12 w12; unset ONS
echo "== with 256-bit values in the outer tree"; b aggregate a -DPNB=32; both 10 w12
echo "== the long proof, then with the columns that 113 bits need"
b long a; both 10 w12; b long113 a; both 10 w12
echo "== more messages hidden"; b aggregate a $more; both 10 w12
echo "== also level 1 pinned"; b aggregate a $more $pin; export ONN=2; both 10 w12
echo "== also a third proof"; b aggregate3 a $more $pin; both 10 w12; unset ONN
echo "== tests of Sections C and D on 128 wallet proofs"
b aggregate a -DPGQ=10; $w/a t 7 $w/w12 8
echo "== a bad wallet proof: dropped, then forced in as [checks off, lie: validator]"
for p in 1:2 6:1 9:1; do $w/g 1 3 $w/bad ${p%:*} >/dev/null; printf 'cheat %s: ' ${p%:*}; $w/a c 7 $w/w12 $w/bad 0 ${p#*:} | tail -1; done
echo "== the outer constraints against Check'"
b test_relation a; $w/a 10 4
echo "== inner layers, hidden messages checked in the clear"
for f in "" "$more"; do b test_layers a $f; $w/a 7 1 6 | sed -E 's/ \| best.* \| ([0-9]+ B), V.*/ | \1/; /^min ms/d'; done
u() { sed -E 's/ [0-9.]+ ms$//; /^min ms/d'; }
echo "== plain layers"
b test_plain_layers a; $w/a 9 256 1 1 | u; $w/a 10 768 1 3 | u
b test_plain_layers a -DHR=24; $w/a 9 512 1 5 | u
echo "== outer commitment"
b test_pinned_commit a -DPGQ=10 -DPNS=1; $w/a 13 10 40 25 25 25 25 16 16 16; $w/a 13 11 40 25 25 16 16
echo "== outer commitment, weakened to one opened column and no grinding"
TC=1 $w/a 11 11 1200 16
rm -f "$w/w12" "$w/w24" "$w/bad" "${w:?}"/b.*
