#!/bin/sh
# builds the crate and writes the deterministic outputs
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
r() { cargo run -q --release --features w512 --bin "$@"; }
L="19 16 6,2,22,0,5,5,20,0,4,7,18,0 2 1"
{ r decode -- 1 34 20 2000; r decode -- 0 42 20 2000; } > decode.out
r form > form.out
r total > total.out
r extract > extract.out
r activation > activation.out
o=$(r leaf -- 1 34 0 65535 90 8 2 1 && r leaf -- 0 42 0 65535 90 8 2 1 && r leaf -- 0 34 0 65535 90 8 2 1)
printf '%s\n' "$o" | grep -v '^ms ' > leaf.out
o=$(r seal -- 1 34 0 65535 90 4 1 1 $L && r seal -- 0 42 0 65535 90 6 3 2 $L)
printf '%s\n' "$o" | grep -oE '^(\[Lv|m |err |cut ).*|.*accept=.*|seal [0-9]+ B|^Vis.*keys [0-9]+' > seal.out
