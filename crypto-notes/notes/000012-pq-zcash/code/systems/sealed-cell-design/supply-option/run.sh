#!/bin/sh
# run.sh build DIR: builds the programs and proves 6,144 cells (about 25 core-minutes, 0.4 GB).
# run.sh tests DIR: rewrites values.out, bridge.out and faults.out.    run.sh times DIR: rewrites times.out, on one core.
cd "$(dirname "$0")" || exit 1
o=$2; mkdir -p $o; cases=$(cut -d'|' -f1 seal_shapes.out | sed 's/ $//; s/ /-/g')
shape() { line=$(grep "^$(echo $1 | tr - ' ') |" seal_shapes.out); flags=$(echo "$line" | cut -d'|' -f2); export KEEL=$(echo "$line" | cut -d'|' -f3 | tr -d ' '); }
short() { c=$1; shift; shape $c; LAYOUT=$(cat $o/layout-$c) $o/short-$c $o/${c%-*}.bin ${c##*-} "$@" | grep -v -E '^(level|pin)'; }
case $1 in
build)
  for r in 12 24; do sh build.sh values $o/values$r $r || exit 1; done
  [ -f $o/112-12.bin ] || { $o/values12 112 prove 4096 1 $o/112-12.bin $(nproc); $o/values12 124 prove 1024 1 $o/124-12.bin $(nproc); $o/values24 112 prove 1024 1 $o/112-24.bin $(nproc); }
  sh build.sh long $o/long 12 -DSET=112 -DNCALL=512 -DFIN=2560 || exit 1
  for c in $cases; do      # a first run in a large outer table counts its calls, and layout.c arranges them
    r=$(echo $c | cut -d- -f2); shape $c; sh build.sh short $o/short-$c $r $flags || exit 1
    sh ../../../short-proofs/short-block-proof/prover/build.sh layout $o/layout -DHR=$r $flags || exit 1
    echo 15,9,32,32 > $o/layout-$c; $o/layout $(short $c time | grep -o 'outer calls.*' | cut -d' ' -f3,4) | tail -n 1 > $o/l; mv "$o/l" "$o/layout-$c"
  done;;
tests)
  [ -x $o/values12 ] || { echo "run run.sh build first" >&2; exit 1; }
  (cd ../../../shared/sealed-cells && RUSTFLAGS="-C target-cpu=native" cargo build -q --release -p sc-authority --bin bridge) || exit 1
  { $o/values12 112 attacks; $o/values12 124 attacks | grep -E '^(rounds|honest|attacks|flipped)'; $o/values24 112 attacks | grep -E '^(rounds|honest|attacks|flipped)'; } > values.out
  { (cd ../../../shared/sealed-cells && RUSTFLAGS="-C target-cpu=native" cargo run -q --release -p sc-authority --bin bridge -- $o/bridges.bin 2>/dev/null)
    $o/values12 112 prove 8 1 $o/bridged.bin 1 $o/bridges.bin; } > bridge.out
  { echo "K0"; short 112-12-6 faults 10; echo "L"; $o/long $o/112-12.bin 6 faults 10; } > faults.out;;
times)
  [ -x $o/values12 ] || { echo "run run.sh build first" >&2; exit 1; }
  { $o/values12 112 time 41; $o/values12 124 time 41; $o/values24 112 time 41
    echo "K0"; for c in $cases; do short $c time $((1 << ${c##*-})) 5; done; short 112-12-7 time 75 5
    echo "L"; $o/long $o/112-12.bin 10 time 1024 5; } > times.out;;
esac
