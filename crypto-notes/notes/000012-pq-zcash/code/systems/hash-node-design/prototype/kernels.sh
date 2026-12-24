#!/bin/sh
# kernels.sh: the figures of Section E.1, as in kernels.out. RUN1 is a prefix that pins a command to one core.
# Each line of phases gives the least, median and mean time of a proof and the least time of each phase, in ms.
set -e; cd "$(dirname "$0")"; P=../../../shared/cell-prototype; T=${CARGO_TARGET_DIR:-target}
(cd "$P" && RUSTFLAGS="-C target-cpu=native" cargo build -q --release --target-dir "$T" -p prover --bin phases 2>/dev/null)
(cd "$P" && RUSTFLAGS="-C target-cpu=skylake-avx512" cargo build -q --release --target-dir "$T/no-gfni" -p prover --bin phases 2>/dev/null)
(RUSTFLAGS="-C target-cpu=native" cargo build -q --release --target-dir "$T" --bin acc_bench 2>/dev/null)
at() { case $T in /*) echo "$T";; *) echo "$1/$T";; esac; }
one() { RAYON_NUM_THREADS=1 ${RUN1:-taskset -c 0} "$@"; }
shape() { awk -v n=$1 '$1 == n { print $4 "@1" }' ../shapes/shapes.txt; }
grep -m1 'model name' /proc/cpuinfo | sed 's/.*: /machine: /'
for s in C_S RF_S speed small; do echo "== $s"; one "$(at $P)/release/phases" "$(shape $s)" 21; done
echo "== the cell design's shape"; one "$(at $P)/release/phases" 10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1 21
for s in C_S speed; do echo "== $s, without GFNI and wide carry-less multiplication"; one "$(at $P)/no-gfni/release/phases" "$(shape $s)" 11; done
echo "== steps and accumulators on the full registry"; one "$(at .)/release/acc_bench"
