#!/bin/sh
# instance.sh VARIANT DIR WORK: makes a chain and keeps the provers' files in WORK, then runs the test of chain_safe on them.
# DIR holds the circuits that circuits.sh wrote (seeded or cube-root).
set -e
here=$(cd "$(dirname "$0")" && pwd); exe="python3 $here/../../../lean/build.py --exe"; tools=systems/recursive-machine-checks/tools; out=
[ $1 = seeded ] || { tools=short-proofs/self-verifying-proof-coding/$1/run; out=-$1; }
mkdir -p "$3"; dir=$(cd "$2" && pwd); work=$(cd "$3" && pwd); ulimit -s unlimited
RUSTFLAGS="-C target-cpu=native" cargo build -q --release --manifest-path "$here/instance-files/Cargo.toml" || exit 1
{ BLOCKS=$work/blocks RUSTFLAGS="-C target-cpu=native" cargo run -q --release --manifest-path "$here/instance-files/Cargo.toml" "$dir" 2 "$exe $tools/Node.lean" "$work" || exit 1
  $exe $tools/RunChain.lean "$dir" "$work" 2>&1; } > "$work/instance$out.tmp" || exit 1
mv "$work/instance$out.tmp" "$here/instance$out.out"
