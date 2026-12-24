#!/bin/bash
# compare.sh DIR ROUNDS shape.. : compares the model with real proofs. DIR is prepared by recursive-design/prepare.sh.
# An unmasked proof is a function of its input and of the circuit files. So each of ROUNDS rounds changes the files'
# digest, by a counter in place of the sources, and proves every file DIR/input.*.
H=$(cd "$(dirname "$0")/.."; pwd); D=$(realpath "$1"); R=$2; shift 2; ulimit -s 65536; export OMP_STACKSIZE=64M
W=$(mktemp -d) || exit; trap 'rm -r "$W"' EXIT; cd "$W" || exit; head -c 32 /dev/urandom > secret; export SECRET=secret
for s; do f=$H/shapes/recursive-design-$s.txt; T=$H/bin/terminal; p=suffix; e=178
 grep -q ' R=12 ' $f && T=$T-twelve; grep -q lam=128 $f && T=$T-128; grep -q ' nb=1957 ' $f && p=sent && e=1320
 for r in $(seq $R); do echo ${SEED:-0} $r > counter; pin=$($T m image 1 1 1 $D/$p $f counter | cut -c1-64)
  $T p image $D/$p proof $(for i in $D/input.*; do echo $i $D/list; done | head -n ${INPUTS:-99}) | grep ' accept 1 '
  $T v image $pin $D/list proof.0 10 >> checks
 done > proofs; [ -s proofs ] || exit 1
 awk -v s=$s -v m="$(python3 $H/lengths/model.py $f $e | tail -n 1)" -v c="$(sed 's/.*format) \([0-9.]*\), warm mean \([0-9.]*\).*/\2 \1/' checks | sort -n | awk '{a[NR]=$1; b[NR]=$2} END {print a[int((NR+1)/2)] " ms warm, " b[int((NR+1)/2)] " ms first"}')" '
  {for (i = 1; i < NF; i++) if ($i == "core-s") s_ = $(i + 1)
   n++; x+=$5; y+=$5*$5; t+=s_; if(!lo||$5<lo)lo=$5; if($5>hi)hi=$5; if(!tl||s_<tl)tl=s_; if(s_>th)th=s_}
  END {printf "%s: %d proofs, mean %.0f bytes (%d to %d, error of the mean %.0f), prover %.1f core-s (%.1f to %.1f), check %s | model: %s\n", s, n, x/n, lo, hi, sqrt((y/n-x*x/n/n)/n), t/n, tl, th, c, m}' proofs
 rm checks
done
