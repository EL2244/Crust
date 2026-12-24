#!/bin/sh
# times.sh [PART..]: rewrites the times, one file a part, in times/. Each figure is a median in ms on one core, unless its key names another unit. It fails if a build or a program fails.
# RUN1 and RUN4 are prefixes that pin a command to one core and to four; the programs under RUN4 prove their payments on four cores and time the rest on one.
cd "$(dirname "$0")" || exit 1; export RUSTFLAGS="-C target-cpu=native"; mkdir -p times
A="wallet shapes tower blocks mldsa sync cell untuned no_gfni"
for p; do case " $A " in *" $p "*) ;; *) echo "usage: times.sh [PART..], with parts among: $A" >&2; exit 2;; esac; done
F=$(mktemp) || exit 1; trap 'rm -f "$F"' EXIT; failed() { echo "failed: $*" >&2; echo 1 > "$F"; }
cargo build -q --release 2>/dev/null || exit 1; (cd ../../../shared/cell-prototype && cargo build -q --release --bin cell_times 2>/dev/null || exit 1) || exit 1
B=${CARGO_TARGET_DIR:-target}/release; C=${CARGO_TARGET_DIR:-../../../shared/cell-prototype/target}/release
one() { RAYON_NUM_THREADS=1 ${RUN1:-taskset -c 0} "$@" || failed "$@"; }; four() { RAYON_NUM_THREADS=4 ${RUN4:-taskset -c 0-3} "$@" || failed "$@"; }
for p in ${@:-$A}; do { grep -m1 'model name' /proc/cpuinfo | sed 's/.*: /machine\t/'; case $p in
    wallet) for m in small large cyclic long; do one "$B/wallet_times" $m; done;;
    shapes) one "$B/shape_bench";;
    tower) four "$B/tower_times" 1536; for m in unpinned large cyclic; do four "$B/tower_times" 64 $m; done;;
    blocks) four "$B/blocks" 1 64 512 1536; one "$B/rules_only" 1536;;
    mldsa) four "$B/ml_times" F; four "$B/ml_times" S;;
    sync) one "$B/sync_bench" trees 25; for s in small large; do one "$B/sync_bench" steps $s | sed "s/^/$s./"; done;;
    cell) four "$C/cell_times" 1536;;
    untuned) export UNTUNED=1; { one "$B/wallet_times" pay; four "$B/tower_times" 64; four "$C/cell_times" 64; } | sed 's/^/untuned_/'; unset UNTUNED;;
    no_gfni) RUSTFLAGS="-C target-cpu=skylake-avx512" cargo build -q --release --bin wallet_times --bin shape_bench --target-dir "$B/../skx" 2>/dev/null || exit 1
        { one "$B/../skx/release/wallet_times" pay; one "$B/../skx/release/shape_bench"; } | sed 's/^/no_gfni_/';;
esac; } > "times/$p.out"; done
[ ! -s "$F" ]
