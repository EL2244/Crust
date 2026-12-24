#!/bin/bash
# compare.sh WORK SEEDS: after lake build llrun, runs fuzz.py for the seeds below SEEDS and llrun on what it wrote, with new bytes 0 and 0xa5.  It prints for each lowering the number of equal values,
# of panics (stuck), of other calls that are stuck and of differences, and fails on a difference.
set -eo pipefail; t=$(dirname $(realpath $0)); llrun=${LLRUN:-$t/../../../../.lake/build/bin/llrun}; seeds=$(seq 0 $(($2 - 1)))
echo "$seeds" | xargs -P $(nproc) -I@ python3 $t/fuzz.py @ $1/@
for s in $seeds; do for f in $1/$s/*.ll; do for junk in 0 165; do $llrun $f $1/$s/calls $junk | paste -d' ' - $1/$s/expected | sed "s/^/$(basename $f .ll) /"; done; done; done |
  awk '{n[$1 " " ($2 == $3 ? ($2 == "stuck" ? "panic" : "equal") : $2 == "stuck" ? "stuck" : "DIFFERENT")]++} END {for (x in n) {print x, n[x] | "sort"; bad += x ~ /DIFFERENT/}; close("sort"); exit bad > 0}'
