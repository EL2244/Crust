#!/bin/sh
# Tests of the module one_call of the crate auth.
export RUSTFLAGS="-C target-cpu=native"
cd "$(dirname "$0")/../../shared/blake3-proof" || exit 1
o=$(cargo test --release -p auth --lib -- --test-threads=1 --nocapture one_call 2>/dev/null); s=$?
printf '%s\n' "$o" | sed -E '/^running |^$/d; s/; finished in .*//'; exit $s
