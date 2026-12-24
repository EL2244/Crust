#!/bin/sh
# Builds the programs and runs them on one core at the first parameter set (the ledger at the second); takes about 7 minutes and 18 GB of memory.
# sh run.sh > times.out   (PIN is the command that pins a run to a core)
set -e
cd "$(dirname "$0")"
PIN=${PIN:-taskset -c 2}
B=${CARGO_TARGET_DIR:-target}
cargo build -q --release
gcc -O3 -march=native -DD=3 -DK=2 validator.c -o "$B/validator"
gcc -O3 -march=native hash_table.c -o "$B/hash_table"
gcc -O3 -march=native convolution.c -o "$B/convolution"
grep -m1 'model name' /proc/cpuinfo
run() { echo "== $*"; p=$1; shift; $PIN "$B/$p" "$@"; }
run validator 14 21 19 67500 40
run validator 20 27 24 33750000 1
run release/block 67500 14 21 19 24
run release/block 33750000 20 27 24 22
run hash_table 28 67500
run release/join 14 21 21 132 24
run release/join 20 27 18 1030 22
for i in 1 2 3; do
  run release/pole holder 14 21 132 135000 4
  run release/pole holder 20 18 1030 200000 4
  run convolution 14
  run convolution 20
done
run release/counting 14 21 2 276480000 1 67500
run release/pole ledger 12 20 18 15000 4096 10000 4096
