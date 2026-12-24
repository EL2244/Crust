#!/bin/bash
# ubrun.sh PROOFS OUT [CORPUS]: builds OUT/ubrun from Edge/Core (without its trace), Check/Llvm and Check/Step of PROOFS, in under a minute and without Lake; with CORPUS, runs it (J processes)
# into OUT/verdicts.tsv and OUT/long.tsv (LONG: the readings of the long cases), prints the counts, and fails on a fault whose class is not in known.txt.
set -e; p=$(realpath $1); mkdir -p $2; o=$(realpath $2); t=$(dirname $(realpath $0)); [ -z "$3" ] || c=$(realpath $3); cd $o; cp $p/lean-toolchain .; export LEAN_PATH=$o
if [ -z "$BUILT" ]; then
  l="NistP/Edge/Core Isa/Sym/Trie $(echo NistP/Small/Check/{Llvm,LlvmRun,Taint,Step,Walk})"; for m in $l; do mkdir -p $(dirname $m); cp $p/$m.lean $m.lean 2> /dev/null || cp $p/../../000015-processor-model/lean/$m.lean $m.lean; done; cp $t/Ubrun.lean .
  sed -i 's/seen := l.reverse ++ s.seen/seen := if l.isEmpty then s.seen else s.seen/' NistP/Edge/Core.lean
  for m in $l Ubrun; do lean -o $m.olean -c $m.c $m.lean; leanc -c -O2 $m.c -o $m.o & done; wait; leanc $(for m in $l Ubrun; do echo $m.o; done) -o ubrun
fi
[ -n "$c" ] || exit 0; n=${J:-$(nproc)}; ulimit -s 4000000; rm -f part*      # whole lines have more calls than the clock of aliases counts
seq 0 $((4 * n - 1)) | xargs -P $n -I{} sh -c "timeout ${T:-3600} ./ubrun $c {} $((4 * n)) > part{}.tsv || echo part {} ended early >&2"; sort -n part*.tsv > verdicts.tsv; rm part*.tsv
for r in ${LONG-0,0,0 165,0,1 0,1,0 257,0,1}; do grep -n "$([ $r = 0,1,0 ] && echo glue)" $c/long.tsv | cut -d: -f1 | sed "s/$/ ${r//,/ }/"; done | xargs -r -P $n -L1 sh -c './ubrun $0 $* || echo "$1	FAULT-long	$2	$3	$4"' $c > long.tsv
awk -F'\t' 'NR == FNR {v[$1] = $2; next} {k = $1; sub(/\/.*/, "", k); n[k " " (FNR in v ? v[FNR] : "MISSING")]++; if (v[FNR] !~ /^(equal|refused)$/) c[v[FNR] " " k " " $8]++} END {for (x in n) print x, n[x]; for (x in c) print "  class", x, c[x]}' verdicts.tsv $c/cases.tsv | sort
cut -f2-5 long.tsv | sort | uniq -c
awk -F'\t' 'FILENAME == ARGV[1] {k[$1]; next} FILENAME == ARGV[2] {v[$1] = $2; next} {split($8, w, " ")} !(FNR in v) || v[FNR] ~ /FAULT/ && !((v[FNR] " " w[1]) in k) {n++} END {print n + 0, "faults that are not known"; exit n > 0}' $t/known.txt verdicts.tsv $c/cases.tsv && ! grep -q FAULT long.tsv
