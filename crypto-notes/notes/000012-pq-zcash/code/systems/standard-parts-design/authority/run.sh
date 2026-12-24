#!/bin/sh
# sh run.sh [tests | bench]: rewrites the outputs. Times are for one core.
set -e
cd "$(dirname "$0")"
M="--manifest-path ../../../shared/sealed-cells/Cargo.toml -q --release"
export RUSTFLAGS="-C target-cpu=native"
if [ "$1" != bench ]; then
    cargo run $M --bin test_a vectors | python3 key_digest.py > key_digest.out
    cargo test $M -p sc-mldsa --test apart --test behind > /dev/null
    for s in edges flips attacks forced evaluators keys lane; do cargo run $M --bin test_a $s > $s.out; done
    cargo test ${M% -q*} --release -p sc-rows -- --nocapture --test-threads 1 all ball stock_87 whole_87_variant_2 2>&1 |
        grep -E '^test [a-z_0-9]+ \.\.\.|^ball|^ok$|FAILED' > parts.out
fi
if [ "$1" != tests ]; then
    export RAYON_NUM_THREADS=1 GLIBC_TUNABLES=glibc.malloc.arena_max=1
    a() { cargo run $M --bin bench_a -- "$@"; echo; }
    {
        for r in 1 2 3 4; do a product $r page 11; a product $r pinned 11; done
        a adder 3 adder 11
        a shared 3 page 3
        cargo run $M --bin bench_p 21
    } > bench.out
    cargo run $M --bin bench_behind 7 > ../../sealed-cell-design/mldsa-option.out
    # a core with AVX-512 alone
    export RUSTFLAGS="-C target-cpu=skylake-avx512" CARGO_TARGET_DIR="${CARGO_TARGET_DIR:-target}/plain"
    for r in 1 2 3; do a product $r page 7; done > bench_plain.out
    { echo; echo "Without GFNI and wide carry-less multiplication:"; cargo run $M --bin bench_behind 3 | grep '^time'; } >> ../../sealed-cell-design/mldsa-option.out
fi
