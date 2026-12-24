#!/bin/sh
# run.sh DIR [times]: lays out the circuits in DIR (about 6 GB) and writes the outputs of this folder
set -e
here=$(cd "$(dirname "$0")" && pwd); w=$here/../../../shared/recursive-proof; bin=$w/target/release; mkdir -p "$1"; cd "$1"
export RUSTFLAGS="${RUSTFLAGS:--C target-cpu=native}"
short="compact-81 hl-81 hh-81 compact-128 hh-128 split-128"
if [ ! -f split-128/key ]; then
  for v in seeded cube-root; do sh "$w/circuits.sh" $v $v > /dev/null; done
  for s in $short; do
    case $s in *81) from=seeded;; *) from=cube-root;; esac
    mkdir -p $s; cp $from/p.* $from/tag1032 $from/variant $s; echo $s > $s/shorter
    # the split merge: m2 and u2 take the relations of mg and up, which then have none
    if [ $s = split-128 ]; then cp $from/p.6 $s/p.12; cp $from/p.2 $s/p.6; cp $from/p.19 $s/p.13; cp $from/p.19 $s/p.2; fi
    echo $s; $bin/lay $s
  done > "$here/circuits.out"
fi
if [ "$2" = times ]; then
  for series in 1 2; do
    $bin/shorter time 30 seeded compact-81 hl-81 hh-81; $bin/shorter time 30 cube-root compact-128 hh-128 split-128
  done > "$here/times.out"
  for s in seeded cube-root $short; do $bin/timings $s store > /dev/null; $bin/shorter memory 0 $s; done > "$here/memory.out"
  exit
fi
$bin/child_costs > "$here/child_costs.out"
cat "$here/../shapes.txt" "$here/../../folded-row-per-level/shapes.txt" | grep -v '^multipliers\.' | $bin/lengths 5000 > "$here/lengths.out"
for s in $short; do { $bin/shorter run 70 $s > $s/chain; $bin/shorter faults 23 $s > $s/faults; { echo $s; $bin/solver $s; } > $s/solver; } & done; wait
for f in chain faults solver; do for s in $short; do cat $s/$f; done > "$here/$f.out"; done
