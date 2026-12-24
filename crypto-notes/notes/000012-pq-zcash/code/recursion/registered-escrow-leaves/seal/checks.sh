#!/bin/sh
# builds the crate and writes the deterministic outputs
export RUSTFLAGS="-C target-cpu=native"
r() { cargo run -q --release --features w512 --bin "$@"; }
S="484 4 4 1 1 4 65535 90"
L="19 16 6,2,22,0,5,5,20,0,4,7,18,0 2 1"
r tests | grep -v '^ms ' > tests.out
cargo run -q --release --bin tests | grep -v '^ms ' > tests_360.out
r leaf_bench -- $S 8 2 1 | grep -v '^ms ' > leaf_bench.out
G=2 r keccak_bench -- 8 6 512 64 64 15 8 12 8,2,8,2,4,3,8,2,3,4,8,2 neg | grep -oE '^(Lv|gf|flipped).*|.*accept=[a-z]*' > keccak_bench.out
{ r seal_bench -- $S 2 2 1 $L; r seal_bench -- $S 2 2 2 $L; } | grep -oE '^(\[Lv|m |err |cut |violations ).*|.*accept=.*|seal [0-9]+ B|^Vis.*keys [0-9]+' > seal_bench.out
