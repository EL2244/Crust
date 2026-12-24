#!/bin/sh
# scan.sh build [CPU] | run: times the KEM instances and a wallet's trials, built for three instruction sets.
# CPU names the AVX-512 target (default native). run prints one pass; pin it to one core, and merge passes with scan_tables.py. Needs note 000003 beside this note.
cd "$(dirname "$0")"; T=${SCAN_DIR:-${TMPDIR:-/tmp}/sealed-scan}
case $1 in
build) mkdir -p $T
  for t in avx512:${2:-native} avx2:x86-64-v3 sse2:x86-64; do
    (cd ../../shared/sealed-cells/scan || exit; RUSTFLAGS="-C target-cpu=${t#*:} -C target-feature=+pclmulqdq" \
      cargo build -q --release --target-dir $T/target-${t%:*} 2> /dev/null)
    cp $T/target-${t%:*}/release/scan $T/scan-${t%:*}; done;;
run) grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
  echo "microseconds, tenth percentile/median of 512 runs; AWS-LC, BLAKE2b and BLAKE3's keyed output choose their own vector code"
  for t in avx512 avx2 sse2; do echo "# $t"; $T/scan-$t; done;;
esac
