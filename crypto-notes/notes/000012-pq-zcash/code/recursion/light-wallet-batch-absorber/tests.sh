#!/bin/sh
# Sizes, call counts and negative tests; timings go to stderr.
# wallet arguments: opened columns t, row width k, columns M, rows, tests (negative: adaptive cheating runs);
#   a sixth argument evicts the caches before each timed proof
# environment: AR tree arities, GB grinding bits, HB test-row bytes, T0 seeded columns, ZZ seeded openings,
#   TQ paths are padded to the 1/TQ quantile of the sibling count (default 2), EXPAND the block prover's expansion, TABLE one table pass,
#   FRONT tests of the layout, TOUCH maps all memory before the first proof (2: and evicts the caches)
# block proof arguments: log2 of the calls, repetitions, tests
set -e
cd "$(dirname "$0")/bin"
echo "# last-round error at weakened shapes"
AR=2224 HB=80 TQ=1 ./blake_plain 4 128 512 14 -6000
AR=444 TQ=1 ./turbo128_plain 4 64 512 26 -6000
echo "# wallet tests"
AR=222222 GB=4 EXPAND=1 ./turbo256 52 64 512 26 20
AR=444 GB=4 EXPAND=1 ./turbo128 52 64 512 26 20
AR=222222 GB=4 TABLE=1 ./turbo256 52 64 512 26 0
echo "# layouts"
AR=222222 GB=4 FRONT=1 ./turbo256 52 64 512 26 0
AR=444 GB=4 FRONT=1 ./turbo128 52 64 512 26 0
AR=444 GB=4 FRONT=1 ./shake128 52 64 512 26 0
echo "# block proofs"
./block_turbo256 13 1 50
./block_turbo128 13 1 50
for b in 15 17 18; do ./block_turbo256 $b 1 0; done
for b in 14 15 17 18; do ./block_turbo128 $b 1 0; done
./block_shake128 15 1 0
