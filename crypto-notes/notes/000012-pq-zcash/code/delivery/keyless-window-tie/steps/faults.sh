#!/bin/bash
# faults.sh DIR : cheating provers against the upper circuits and the wallet's own tests, on small shapes. Each makes a
# false table, hint or list and adjusts the rest of its inputs, so that one check stands in the way. That check is then deleted.
K=$(cd "$(dirname "$0")/.."; pwd); S=$K/hash/shapes.txt; T="python3 $K/steps/tie.py"; mkdir -p $1/faults; cd "$1/faults" || exit
for s in small epoch-small; do $T release $s $s > /dev/null || exit 1; done
$T release-small r small epoch-small > /dev/null || exit 1
[ -x $K/bin/window ] || { echo "build $K/bin/window first" >&2; exit 1; }
make() { mkdir -p $2; [ $1 != small ] || SURPLUS=5 $K/bin/window $S small $2 0.06 0.1 > /dev/null 2>&1; }
check() { if [ $1 = small ]; then $K/bin/wallet-hooks $S $*; else $K/bin/epoch-tie-hooks check $*; fi 2> /dev/null | cut -d, -f1; }
verdict() { $T prove $* 50000 2>&1 > /dev/null | grep refused || check $*; } # shape, release, folder
try() { # shape, release, fault, check, what it is
  export FAULT=$3; make $1 f; printf '%s: %s' "$5" "$(verdict $1 $2 f)"
  if [ $4 -ge 80 ]; then echo "; without test $4 $(DEL=$4 check $1 $2 f)"; return; fi
  rm -rf "$2-m"; DEL=$4 $T mutate $1 $2 $2-m > /dev/null; echo "; without check $4 $(DEL=$4 UPPER=1 verdict $1 $2-m f)"
}
try small small point 60 'a link on another table, with shares at a point that makes up for it'
try small small inner-point 60 'the same, at a coordinate inside the runs'
try small small swap-runs 61 'two runs of rows exchanged'
try small small late-run 62 'rows with no paths, and a live run past row R'
try small small cap 63 'a run that climbs to another cap'
try small small overlap-run 64 'rows of two runs of Tags that do not overlap'
try small small keys 65 'prints under another key in one proof of B'
try small small table 66 'a link on another table'
try small small tags-table 66 'the same, for Tags'
try small small omit 67 'a bundle left out'
try small small dead-run 68 'rows with no paths below row R'
try small small link-rows 69 'hints for more rows than the table has'
try epoch-small epoch-small table 71 'a link on another table of Files'
try epoch-small epoch-small point 72 'the same, with K at a point that makes up for it'
try small small cap-tail 80 'a cap with a node past the end of the table'
try epoch-small epoch-small record 92 'a tie for another tree than the headers record'
try small small odd-rows 81 'a row count that ends inside a run'
try small small few-buckets 82 'hints that leave out the last buckets'
try small small long-surplus 83 'a surplus over its limit'
try small small rows-fall 84 'boundaries whose rows do not rise'
try small small filter-order 85 'a filter out of order'
try small small filter-tail 85 'an item of the filter that no live run reads'
try small small branch 86 'a header of another branch'
try small small anchor 87 'roots that are not under the last anchor'
try small small no-grind 88 'challenges with no bits ground'
SFAULT=2 try small r/small none 70 'a false value of a circuit table in U, and the true one in S'
try small r/small omit 67 'a bundle left out, with Protocol S'
cmp -s r/small/final.check r/small-m/final.check && echo "the two releases have one verifier for the final proof"
echo "the same tie under the entry of the true release: $(check small r/small f)"
