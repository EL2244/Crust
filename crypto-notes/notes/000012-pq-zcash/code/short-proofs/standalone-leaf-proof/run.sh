#!/bin/sh
# tests.out: the checks. bench.out: sizes, single-core times and memory. The tests of the eleven sets run side by side, and take ten minutes of processor time.
cd "$(dirname "$0")" && bash build.sh || exit 1
sets="main fast short main128 fast128 short128 preimage deep exclusion exclusion128 chain"
case ${1:-all} in all | tests)
    for s in $sets; do build/$s test $([ $s = main ] && echo 2000 || echo 60) > build/$s.log 2>&1 || echo "FAIL $s" >> build/$s.log & done
    wait
    for s in $sets; do cat build/$s.log; done > tests.out
    python3 check_shake.py >> tests.out || exit 1
    python3 check_commitment.py >> tests.out || exit 1
    ! grep FAIL tests.out || exit 1
esac
case ${1:-all} in all | bench) {
    grep -m1 'model name' /proc/cpuinfo
    for s in $sets; do
        build/$s bench 200
        for i in 1 2 3 4 5 6 7 8 9; do build/$s first; done | sort -n | sed -n '1p;5p;9p' | xargs echo "$s: first proof of a process, ms, least, median and most of nine:"
    done
    build/main tape 10
    ${CC:-gcc} -O2 -march=native -fno-strict-aliasing -DCOUNT -DSET_main main.c -o build/count && build/count count
    (cd ../../shared/blake3-proof && RUSTFLAGS="-C target-cpu=native" cargo build -q --release -p prover)
    for s in 8,49,1,1,8,0,560,6,11,33,18 8,49,1,1,8,0,560,6,9,44,16; do
        echo "mergeable BLAKE3 proof, shape $s:" $(RAYON_NUM_THREADS=1 ../../shared/blake3-proof/target/release/leaf $s 2>/dev/null)
    done
} > bench.out
esac
