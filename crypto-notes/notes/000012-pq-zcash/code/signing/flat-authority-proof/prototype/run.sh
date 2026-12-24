#!/bin/sh
# Rewrites ../shapes.txt, keys.out, tests.out, bench.out, mldsa.out, tower.out and seal.out. Times are for one core.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native -A warnings"
M="--manifest-path ../../../shared/sealed-cells/Cargo.toml -q --release"
python3 shapes.py > shapes.tmp
mv shapes.tmp ../shapes.txt
cargo run $M -p sc-flat --bin flat_keys > keys.out
cargo test $M -p sc-flat -- --nocapture --test-threads 1 > tests.tmp 2>&1 || { cat tests.tmp >&2; exit 1; }
grep -E 'attacks;|forced proofs|^test result: .* [1-9][0-9]* passed' tests.tmp | sed 's/; finished.*//; s/^\.//' > tests.out
rm tests.tmp
RAYON_NUM_THREADS=1 cargo run $M -p sc-flat --bin flat_bench > bench.out 2>&1
RAYON_NUM_THREADS=1 cargo run $M -p sc-mldsa --bin flat_mldsa > mldsa.out
RAYON_NUM_THREADS=1 cargo run $M -p sc-tower --bin bench_variant -- 512 3 3 4 8 16 > tower.out
sh seal.sh > seal.out
