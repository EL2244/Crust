#!/bin/sh
# Circuit sizes, security levels and proof lengths; prints counts.out, or counts-keyed.out with the argument keyed.
export RUSTFLAGS="-C target-cpu=native"
A=10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1
B=10,50,1,1,8,1,232,6,12,41,20,4,12,16,14/50,387,3@2
T=1
if [ "$1" = keyed ]; then
  export RUSTFLAGS="$RUSTFLAGS --cfg keyed" CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target/keyed}
  A=10,26,1,1,8,0,336,5,13,40,14,4,13,15,17/74,590,4@1
  B=10,26,1,1,8,0,352,5,13,40,16,4,13,15,18/77,605,4@2
  T='[02]'
fi
r() { cargo run -q --release --bin "$@" 2>/dev/null; }
echo "cell circuit"; r bench_cell ap $A 0 0; r bench_cell ap $B 1 0
echo "shapes: leaves, then wide, down, pair, terminal, deep, deep terminal"
r bits $A $B $(grep -oE "1[1-7],(52|106),1,0,0,$T,[0-9,]+/[0-9,]+@[0-9]+" stamp/src/lib.rs)
echo "tower over 128 cells: calls used / available per node circuit, stamp lengths"
r bench_cell ap $A 0 128 | grep -E '^id |^aggregate [0-9]+ B|^seal [0-9]+ B|^pair stamp|bodies'
echo "exclusion paths"; r bench_native 193000 1930000 5800000 | grep -oE '^keys [0-9]+|depth [0-9.]+|packed [0-9]+( B)?' | paste -s
if [ "$1" = keyed ]; then
  echo "the prover's seed, at both depths"; for x in "$A 0" "$B 1"; do r bench_cell ap $x 1 | grep seed; done
  echo "signatures"; cargo test -q --release -p sigrows --test count calls -- --nocapture 2>/dev/null | grep AP
  echo "cell with the line signature"; r bench_cell line $A 0 0; r bench_cell line $B 1 0
fi
