#!/usr/bin/env bash
# native.sh: the tests of code/ and the hashes of fuzz/ on this processor, x86-64 or aarch64. Its output is in results/processors.txt.
set -euo pipefail
cd "$(dirname "$0")/.."
field() { sed -n "s/^$1\s*: //p" /proc/cpuinfo | head -n 1; }
files=$(find code -type f ! -path '*/target/*' ! -name '*.md' ! -name '*.pyc' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum)
echo "$(uname -m), $(field 'model name')$(field 'CPU part'); $(rustc --version | cut -d' ' -f1,2); files ${files:0:12} of code/"
echo "features: $(grep -m 1 -E '^(flags|Features)' /proc/cpuinfo | grep -owE 'vaes|avx512vl|avx512bw|avx512_vnni|asimddp|sha3|dit' | xargs)"
tests() {
    echo "cargo test --locked $*: $(cd code && cargo test --locked "$@" 2>&1 |
        awk '/^test result/ { passed += $4; failed += $6 } /^error/ { failed++ } END { print passed + 0, "passed,", failed + 0, "failed" }')"
}
{
    tests --release
    tests
    tests --release --lib liboqs_in_full -- --ignored
    fuzz/run.sh hashes | tail -n +2
} | awk '{ print } /^FAIL|: 0 passed|[1-9][0-9]* failed/ { bad = 1 } END { exit bad }'
