#!/bin/sh
# run.sh [lean]: writes flips.out, and with lean also first.out. The circuits go to build/.
set -e
cd "$(dirname "$0")"; src=../../shared/recursive-proof; export RUSTFLAGS="-C target-cpu=native"
[ -f build/key ] || sh $src/circuits.sh seeded build > /dev/null
(cd "$src" && cargo build -q --release)
$src/target/release/flips build > flips.out
[ "$1" = lean ] || exit 0
python3 ../../../lean/build.py --exe systems/recursive-machine-checks/tools/CheckFirst.lean "$(pwd)/build" > first.out
