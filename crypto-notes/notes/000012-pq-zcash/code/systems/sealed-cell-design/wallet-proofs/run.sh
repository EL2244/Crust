#!/bin/sh
# Rewrites counts.out, attacks.out and tests.out; with the argument times, times.out and times-no-gfni.out.
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../../../shared/sealed-cells" || exit 1
export RUSTFLAGS="-C target-cpu=native"
F=$(mktemp -u) || exit; trap '[ ! -e "$F" ] || { rm "$F"; exit 1; }' EXIT      # the exit status is 1 if a program or a test fails
w() { cargo run -q --release -p sc-authority --bin wallet -- "$@" 2>/dev/null || touch "$F"; }
if [ "$1" = times ]; then
    export RAYON_NUM_THREADS=1
    w times 40 > "$here/times.out"
    echo "the cell design's proof, mean" >> "$here/times.out"
    (cd ../cell-prototype && cargo run -q --release --bin bench_cell ap 10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1 0 1 2>/dev/null || touch "$F") | grep -E '^(prove|verify)' >> "$here/times.out"
    RUSTFLAGS="-C target-cpu=skylake-avx512" w times 12 > "$here/times-no-gfni.out"
else
    w counts > "$here/counts.out"
    w attacks > "$here/attacks.out"
    { cargo test -q --release -p sc-values -p sc-authority -- --test-threads 1 --format pretty 2>/dev/null || touch "$F"; } | grep '^test [a-z_]* \.' > "$here/tests.out"
fi
