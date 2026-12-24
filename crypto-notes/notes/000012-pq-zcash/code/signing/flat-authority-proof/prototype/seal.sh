#!/bin/sh
# Prints seal.out. The wallet proofs are made on all cores and kept in $PROOFS, and the seals are timed on one.
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native -A warnings" PROOFS="${PROOFS:-$(mktemp -d)}"
b() { cargo run --manifest-path ../../../shared/sealed-cells/Cargo.toml -q --release -p sc-seal --bin bench_seal -- "$@"; }
awk '!seen[$1, $2]++' seal-runs.txt | while read -r x; do b $x 0 > /dev/null || exit 1; done || exit 1
while read -r x; do RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1 b $x 3 || exit 1; done < seal-runs.txt
