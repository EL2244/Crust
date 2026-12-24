#!/bin/sh
# Runs AES, AES-GCM, SHA-3, SHAKE and ML-KEM on published vectors, built for each instruction set of this processor.
#
#   scripts/vectors.sh [DIR]      the files in vectors/, or those in DIR (vectors/README.md)
#
# Prints how many cases pass; fails if any does not.
set -eu
VECTORS=$(realpath "${1:-$(dirname "$0")/../vectors}")
export VECTORS
cd "$(dirname "$0")/.."
log=$(mktemp)
trap 'rm "$log"' EXIT

builds=x86-64-v3
if grep -qw avx512vl /proc/cpuinfo; then builds="$builds x86-64-v4"; fi
echo "$(rustc --version), $(sed -n 's/^model name.*: //p' /proc/cpuinfo | head -1)"
echo "SHA-256 of the files in order: $(cat "$VECTORS"/*.txt | sha256sum | cut -c1-32)"
for build in $builds native; do
    RUSTFLAGS="-Ctarget-cpu=$build -Ctarget-feature=+aes,+pclmulqdq" cargo test -q --locked --release \
        --target-dir "target/$build" -p tf-core -p tf-tcp published -- --nocapture >"$log" 2>&1 || { cat "$log"; exit 1; }
    [ "$(grep -c '^passed ' "$log")" = 10 ] || { echo "not all files were run" >&2; exit 1; }
    echo "$build:" $(grep '^passed ' "$log" | cut -d' ' -f2- | LC_ALL=C sort | paste -sd,  | sed 's/,/, /g')
done
