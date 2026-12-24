#!/bin/sh
# verifiers.sh VARIANT DIR: the ledger and the verifier against Lean's, on the circuits that circuits.sh wrote in DIR (seeded or cube-root).
set -e
dir=$(cd "$2" && pwd); cd "$(dirname "$0")"; src=../../shared/recursive-proof; bin=$src/target/release; exe="python3 ../../../lean/build.py --exe"
tools=systems/recursive-machine-checks/tools; node=$tools/Node.lean; out=
[ $1 = seeded ] || { node=short-proofs/self-verifying-proof-coding/$1/run/Node.lean; out=-$1; }
RUSTFLAGS="-C target-cpu=native" cargo build -q --release --manifest-path $src/Cargo.toml
if [ $1 = seeded ]; then
  w=$(mktemp -d); { $bin/witnesses $w; $exe $tools/LedgerTest.lean $w; } > ledger.out; rm -r "$w"
fi
python3 ../../../lean/build.py $node > /dev/null || exit 1
$bin/agree "$dir" "$exe $node" > agree$out.out
$bin/chain "$dir" 70 0 "$exe $node" > chain$out.out
