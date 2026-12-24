#!/bin/bash
# vectors.sh OUT: builds OUT/rustrun from Check/Flat and what it imports, with Edge/Core without its trace, in a few minutes and without Lake; takes for each curve a sample of the lines of
# code/small/testdata that the crate takes as they are; and runs them on ../x86.ll and ../a64.ll, with new bytes 0 or 0xa5, in 20 minutes for P-384 and longer for P-521.  It fails if a line differs or a run is stuck.
set -eo pipefail; t=$(dirname $(realpath $0)); p=$(realpath $t/../../../..); c=$p/../code/small; mkdir -p $1; cd $1; cp $p/lean-toolchain .; export LEAN_PATH=$PWD
rm -rf NistP Isa; mkdir -p NistP/Edge; cp -r $p/NistP/Edge/include NistP/Edge; cp $t/Rustrun.lean .
build() {      # the module $1, after its imports
  for m in $(sed -n '/^import \(NistP\|Isa\)/ {s/import //; s#\.#/#g; p}' $1.lean); do
    [ -f $m.lean ] || { mkdir -p $(dirname $m); sed 's/seen := l.reverse ++ s.seen/seen := if l.isEmpty then s.seen else s.seen/' $([ ${m%%/*} = Isa ] && echo $p/../../000015-processor-model/lean || echo $p)/$m.lean > $m.lean; build $m; }
  done
  lean -o $1.olean -c $1.c $1.lean >&2
}
build Rustrun; find . -name '*.c' | xargs -P $(nproc) -I@ leanc -c -O3 -DNDEBUG @ -o @.o; leanc -o rustrun $(find . -name '*.c.o') -lLean
for n in 48 66; do
  cat $c/testdata/*.txt | awk -v c=p$((n == 48 ? 384 : 521)) -v n=$((2 * n)) '
    $2 != c || $1 !~ /^(base|mul|sign|verify)$/ {next}
    $1 == "verify" && (length($3) != 2 * n || length($5) != 2 * n || length($4) > 256) {next}
    $1 != "verify" && (length($3) != n || $3 ~ /^0+$/ || $3 ~ (n > 100 ? "^(01ffffff|0[2-9a-f]|[1-9a-f])" : "^ffffffff") || $1 == "mul" && length($4) != 2 * n) {next}
    {k = $1 ($1 == "sign" ? length($6) < 9 : $1 == "mul" ? length($5) < 9 : $6)}      # by operation and by outcome
    seen[k]++ % 97 == 0 && took[k]++ < 3' > v$n
done
ulimit -s 4000000
printf '%s\n' "x86 48 0" "x86 66 165" "a64 48 165" "a64 66 0" |
  xargs -P 4 -L1 sh -c "./rustrun $t/../"'$0.ll $1 $2 '"$c/c v"'$1' | sort
