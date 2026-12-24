#!/bin/bash
# tests.sh : after build.sh, writes the .out files that hold no times; proofs of the two provers are compared by length and a 32-bit checksum
cd "$(dirname "$0")"; ulimit -s 65536; export OMP_STACKSIZE=64M; T=$(mktemp -d) || exit
A="4 10 0,44,15,20;4,32,14,16;4,24,13,18 4"; B="4 12 0,56,16,19;4,36,16,16;4,25,16,17:8,8 4"
nt() { sed 's/ ms (with.* pf / proof /; s/ check .*//'; }
for n in 4096 16384; do
  S=$A; [ $n = 16384 ] && S=$B
  echo "== $n rows: shape, verifier circuit"; SHV=1 bin/child-fast-$n $S e $T 1 103
  echo "== honest proofs; both provers give equal lengths and checksums"
  for r in 0 103 "300 200 7" "1023 1023 1023 1023"; do
    x=$(bin/child-fast-$n $S t 1 $r | nt); y=$(bin/child-reference-$n $S t 1 $r | nt)
    echo "$(echo $x | cut -d' ' -f3-) equal $([ "$x" = "$y" ] && echo yes || echo NO)"
  done
  echo "== cheating commitments"; bin/child-reference-$n $S c 103
  echo "== false statements and witnesses"; bin/child-fast-$n $S n
done > child/child.out
bin/child-fast-4096 $A m 0 1 | python3 child/census.py > child/census.out
bin/child-fast-4096 $A r | python3 child/slice_check.py > child/slice_check.out
for r in "0 0" "0 500 500" "1 103" "2 103"; do bin/extract-4096 $A x $r; bin/extract-16384 $B x $r; done > child/extractor.out
bin/stream_test > files/stream_test.out
LR=10 CS=$(echo $A | cut -d' ' -f3) python3 files/service_test.py bin/service > files/service_test.out
python3 files/service_test.py vectors > files/record_vectors.out
{ bin/reads_test c 1e6 8 14; bin/reads_test d 1e6 8 -8; } | sed 's/ client .* s;//' > reads/reads_test.out
bin/wallet_test t $T > streaming/wallet_test.out
for p in round_errors_table verifier_calls read_costs default_costs noise lattice_sizes sampler_terms ledger_sizes designs; do python3 $p.py > $p.out; done
rm -r "$T"; ! grep -q 'equal NO' child/child.out
