#!/bin/sh
# Builds the crate, runs its tests and writes sizes.out, chain.out, aged.out, refused.out and epoch.out, in about 20 minutes on six cores.
# No proofs are made; times.sh makes them.
set -e; cd "$(dirname "$0")"
cargo build --release && cargo test --release || exit 1
B=${CARGO_TARGET_DIR:-target}/release/prime-builder
large=$(INDEX=large "$B" sizes)
(echo "## own shape"; "$B" sizes; echo "## large shape"; printf '%s\n' "$large" | grep -E '^(ix|sr|sp|st|tr) ') > sizes.out
"$B" chain matrices > chain.out
"$B" aged > aged.out
"$B" refused matrices > refused.out
(echo "## own shape"; "$B" epoch; echo "## large shape"; INDEX=large "$B" epoch) > epoch.out
