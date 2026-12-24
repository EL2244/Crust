#!/bin/sh
# Runs the BLAKE2b-384 prover on three shapes, and prints the size and the verifier's counts.
cd "$(dirname "$0")/../../short-proofs/blake3-leaf-proof/hashes" || exit 1
RUSTFLAGS="-C target-cpu=native" cargo build -q --release --features p2,b2b || exit 1
for s in 11,78,1,1,10,0,7,13,87,20,4,14,50,15 10,80,1,0,0,0,7,12,40,10,3,11,30,7,4,9,20,5 9,40,1,0,0,1,6,12,31,10,5,11,30,7; do
    o=$(target/release/leaf $s 2>/dev/null) || exit 1
    echo "$s: $(echo "$o" | sed 's/.* bytes/bytes/')"
done
