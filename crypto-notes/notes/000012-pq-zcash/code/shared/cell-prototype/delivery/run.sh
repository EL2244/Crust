#!/bin/sh
# Writes vectors.txt, edge.txt, tests.out and the outputs in c/.
set -e; cd "$(dirname "$0")"; export RUSTFLAGS="-C target-cpu=native"
cargo build -q --release --bin kem --bin edge
cargo run -q --release --bin kem vec > vectors.txt
cargo run -q --release --bin edge > edge.txt
o=$(cargo test --features cross -- --test-threads 1 --nocapture 2> /dev/null); printf '%s\n' "$o" | grep . | sed 's/; finished in.*//' > tests.out
for s in l24 l34 l35; do echo "# $s"; sh c/build.sh $s; done > c/kem.out
python3 c/reference.py > c/reference.out
