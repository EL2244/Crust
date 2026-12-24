#!/bin/sh
# Writes sizes.out, and with the argument times also times.out (one core, about ten minutes).
set -e
cd "$(dirname "$0")"
cargo build -q --release
cargo test -q --release
B=${CARGO_TARGET_DIR:-target}/release/plain-calls
"$B" sizes > sizes.out
if [ "$1" = times ]; then for v in 81 128; do "$B" times $v; done > times.out; fi
