#!/bin/sh
# run.sh VARIANT [avx2]: times the prover of seeded (81 kB), johnson, cube-root (128 kB) or unique, and writes VARIANT.out or VARIANT-avx2.out.
# Run it pinned to one idle core. The circuits go to build/, and take about 0.8 GB.
set -e
cd "$(dirname "$0")"; src=../../shared/recursive-proof
if [ "$2" = avx2 ]; then
  cpu="x86-64-v3 -C target-feature=+pclmulqdq"; name=$1-avx2; wide="75"
else
  cpu=native; name=$1; wide="10 75 128 500"; [ $1 = seeded ] || [ $1 = johnson ] && wide="$wide 910"
fi
dir=build/$name
[ -f $dir/key ] || RUSTFLAGS="-C target-cpu=native" sh $src/circuits.sh $1 $dir > /dev/null
RUSTFLAGS="-C target-cpu=$cpu" cargo build -q --release --manifest-path $src/Cargo.toml --target-dir build/target$2 --bin timings --bin wallets
t="build/target$2/release/timings $dir"
{
  grep -m1 "model name" /proc/cpuinfo
  echo "-- cold"; $t store; $t cold; $t cold; $t cold
  echo "-- warm"; $t steps; $t steps; $t history; $t circuits; $t wide $wide; $t validate; [ $1 != seeded ] || [ -n "$2" ] || build/target/release/wallets $dir
} > $name.out
