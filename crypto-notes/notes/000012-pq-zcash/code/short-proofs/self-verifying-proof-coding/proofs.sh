#!/bin/sh
# proofs.sh: builds the sixteen circuits at each radius in build/, runs the test chain and the cheating provers on them, and writes proofs.out.
set -e
cd "$(dirname "$0")"; src=../../shared/recursive-proof; export RUSTFLAGS="-C target-cpu=native"
for v in johnson cube-root unique; do
  [ -f build/$v/key ] || sh $src/circuits.sh $v build/$v > /dev/null
  echo "== $v"
  $src/target/release/chain build/$v 3 0
  mkdir -p build/$v/cheats; $src/target/release/cheaters build/$v build/$v/cheats > build/$v/cheaters
  sed -n '/^A check cut/,$p' build/$v/cheaters
done > proofs.out
