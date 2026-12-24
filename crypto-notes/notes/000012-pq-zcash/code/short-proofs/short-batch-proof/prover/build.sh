#!/bin/sh
# build.sh PROGRAM OUTPUT [-D flags]   PROGRAM: wallets aggregate aggregate3 long long113 test_relation test_layers test_plain_layers test_pinned_commit
# Needs AVX-512 with VBMI, GFNI and VPCLMULQDQ. Without flags it builds the protocol of Sections C and D.
set -e
p=$1; o=$2; shift 2
s=$(dirname "$0"); k=$s/../../../shared/keccak-batch; r=$s/../../../recursion/cross-prover-batching
case "$*" in *-DEND=*) ;; *) set -- "$@" -DEND=1 -DTRI=0;; esac
gc="gcc -O3 -march=native -fno-strict-aliasing -w -I$s -I$k -I$k/../binary-kernels -I$r/row -DNCALL=438 $*"; cc="$gc -DHIDDEN -DGMIN=9 -DPNS=1"
inner="$k/transcript.c $k/layers.c $s/inner_commit.c $s/plain_layers.c"; outer="$s/outer_table.c $s/pinned_commit.c"
case $p in
wallets) $gc $r/row/wallets.c $k/transcript.c -o $o;;
aggregate) $cc $s/aggregate.c $s/back_end.c $inner $outer -o $o -lm;;
aggregate3) # the third proof is a second copy of the outer code under renamed symbols
  $cc -UPNS -DBYT -DDOFF=8 -r -nostdlib $outer $s/plain_layers.c -o $o.third.o
  nm -g --defined-only $o.third.o | awk '{n=$3; if(!sub(/_/,"3_",n)) n=n "3"; print $3, n}' > $o.names
  objcopy --redefine-syms=$o.names $o.third.o
  $cc -DHID -DL3J=9 -DPG1=20 $s/aggregate.c $s/back_end.c $inner $outer $o.third.o -o $o -lm
  rm "$o.third.o" "$o.names";;
long) $gc -DLONG -DGAPN $s/aggregate.c $k/layers.c $r/pcs.c $k/transcript.c -o $o -lm;;
long113) # the long proof with as many columns as 113 bits need
  sed 's/(128\.01-gq/(113.01-gq/' $r/pcs.c > $o.pcs.c; if cmp -s $r/pcs.c $o.pcs.c; then echo "long113: pattern not found in pcs.c" >&2; exit 1; fi
  $gc -DLONG -DGAPN $s/aggregate.c $k/layers.c $o.pcs.c $k/transcript.c -o $o -lm; rm "$o.pcs.c";;
test_relation) $cc $s/test_relation.c $k/transcript.c $k/layers.c $s/inner_commit.c $s/plain_layers.c $s/pinned_commit.c -o $o -lm;;
test_layers) $cc $k/layers_test.c $s/mock_outer.c $k/transcript.c $k/layers.c $s/plain_layers.c -o $o -lm;;
test_plain_layers) $cc $s/test_plain_layers.c $k/transcript.c $s/plain_layers.c -o $o -lm;;
test_pinned_commit) $cc $s/test_pinned_commit.c $k/transcript.c -o $o -lm;;
*) echo "no program $p" >&2; exit 1;;
esac
