#!/bin/sh
# Sizes and single-core times for deals, and for separate proofs of as many hash calls; prints bench.out. About ten minutes and 3 GB.
# With the argument test it prints tests.out.
cd "$(dirname "$0")" || exit
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 GLIBC_TUNABLES=glibc.malloc.hugetlb=1
if [ "$1" = test ]; then log=$(cargo test -- --test-threads=1 2> /dev/null); status=$?; echo "$log" | grep '^test' | grep -v ' 0 passed' | sed 's/; finished.*//'; exit $status; fi
cargo build -q --release && (cd ../../shared/blake3-proof && cargo build -q --release -p prover) || exit 1
grep -m1 'model name' /proc/cpuinfo
for a in "64 1024 2" "128 512 2" "256 512 2" "512 256 2" "1024 128 2" "128 64 2" "128 512 3" "128 512 1" "128 512 2 one-trip" "512 256 2 one-trip"
do ${PIN-taskset -c 0} target/release/bench $a || exit 1; done
# a fast and a short shape for each size, with round errors below 2^-128
for s in 8,49,1,1,8,0,560,6,9,43,16 8,49,1,1,8,0,560,6,12,29,18 8,49,1,1,8,0,800,6,9,46,16 8,49,1,1,8,0,800,6,12,31,18 \
  9,49,1,1,8,0,164,6,9,52,16,3,10,30,16 9,49,1,1,8,0,164,6,12,33,18,3,11,27,18 10,49,1,1,8,0,290,6,9,61,16,3,10,33,16 10,49,1,1,8,0,290,6,12,37,18,3,11,29,18 \
  11,49,1,1,8,0,274,6,10,60,16,4,9,37,16 11,49,1,1,8,0,274,6,12,42,18,4,11,29,18
do echo "separate $s"; ${PIN-taskset -c 0} ../../shared/blake3-proof/target/release/leaf $s 2>/dev/null || exit 1; done
