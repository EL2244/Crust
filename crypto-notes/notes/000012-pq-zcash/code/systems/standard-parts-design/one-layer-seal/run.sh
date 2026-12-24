#!/bin/sh
# Rewrites the outputs; with the argument bench, only bench.out and tables.out. TIMER may prefix each timed run.
set -e
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
M="--manifest-path ../../../shared/sealed-cells/Cargo.toml -q --release -p sc-seal"
if [ "$1" = bench ]; then
  export PROOFS="${PROOFS:-$(mktemp -d)}"
  awk '$2 == $3 && $2 <= 1536 && $2 > n[$1] { n[$1] = $2; f[$1] = $4 } END { for (w in n) print w, n[w], n[w], f[w] }' runs.txt |
    while read -r x; do cargo run $M --bin bench_seal -- $x 0 > /dev/null; done   # makes the wallet proofs on all cores
  while read -r world p a format; do
    RAYON_NUM_THREADS=1 OMP_NUM_THREADS=1 $TIMER cargo run $M --bin bench_seal -- "$world" "$p" "$a" "$format" 3
    printf 'time on one core of%s\n\n' "$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"
  done < runs.txt > bench.out
  python3 tables.py > tables.out
  exit
fi
cargo run $M --bin seal_shapes -- r3 listed > formats.out
python3 levels.py > levels.out
cargo test $M -- --nocapture 2>&1 | grep -E 'refuse|^test result: .* [1-9][0-9]* passed' | sed 's/; finished.*//; s/^\.//' > tests.out
cargo run $M --bin program_test -- 3 60000 160000 1 > program_test.out
