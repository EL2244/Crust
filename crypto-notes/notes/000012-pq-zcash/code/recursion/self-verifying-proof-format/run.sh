#!/bin/sh
# run.sh [lean]: writes solver.out, cheaters.out and variants.out, and with lean also second_verifier.out. The circuits go to build/.
set -e
cd "$(dirname "$0")"; src=../../shared/recursive-proof; export RUSTFLAGS="-C target-cpu=native"
[ -f build/key ] || sh $src/circuits.sh seeded build > /dev/null
cargo build -q --release --manifest-path $src/Cargo.toml
$src/target/release/solver build > solver.out
mkdir -p build/cheats; $src/target/release/cheaters build build/cheats > cheaters.out
for v in johnson cube-root unique; do
  [ -f build/$v/key ] || sh $src/circuits.sh $v build/$v > /dev/null
  echo "$v"; $src/target/release/cheaters build/$v
done > variants.out
[ "$1" = lean ] || exit 0
$src/target/release/flips build > /dev/null   # writes an object of each circuit
d=$(pwd)/build; lean="python3 ../../../lean/build.py --exe systems/recursive-machine-checks/tools/CheckObjects.lean $d"
{
  $lean $d/o.*
  $lean flip 7 $d/o.mg $d/o.seal $d/o.dn
  $lean $d/cheats/o.* | tail -n +2 | cmp - $d/cheats/verdicts && echo "both verifiers agree on $(wc -l < $d/cheats/verdicts) objects of the cheating provers"
} > second_verifier.out
