#!/bin/sh
# Writes the saved outputs. With the argument lean, also lean.out.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
t=$(cargo test --release --test key_proof -- --test-threads=1) || { echo "$t"; exit 1; }
echo "$t" | grep '^test ' | sed 's/; finished.*//' > tests.out
cargo run -q --release --bin vectors > vectors.txt
cargo run -q --release --bin vectors keys > keys.out
cargo run -q --release --bin counts > counts.out
cargo run -q --release --bin bench > bench.out
python3 check.py > check.out
[ "$1" != lean ] || python3 ../../../lean/build.py --exe signing/signer-proof-payments/tools/RunKeyProofs.lean "$PWD/vectors.txt" > lean.out
