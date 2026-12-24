#!/bin/sh
# run.sh [MODULE]: checks the seal's circuit and seals unusual tables, and writes call_blocks.out and sealing.out. The circuits go to build/.
# Given the recursive module's work folder, it does the same for the module's seals, and writes module.out.
set -e
[ $# = 0 ] || M=$(realpath "$1")
cd "$(dirname "$0")"; src=../../shared/recursive-proof; export RUSTFLAGS="-C target-cpu=native"
cargo build -q --release --manifest-path $src/Cargo.toml
if [ -n "$M" ]; then
  { for r in five eight; do python3 call_blocks.py $M/$r/c.17; done; $src/target/release/sealing $M/eight/c.17 $M/eight/key $M/chain-eight/*.assignment; } > module.out
  exit
fi
[ -f build/key ] || sh $src/circuits.sh seeded build > /dev/null
python3 call_blocks.py build/c.65 > call_blocks.out
$src/target/release/sealing build > sealing.out
