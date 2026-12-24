#!/bin/sh
# Writes reference/tests.out (the crate's tests) and circuit_tests.out (the circuits in the crate auth).
# The second run selects the four hypertree modules. The four tests that it filters out are those of the module one_call, a different signature.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native"
t() { o=$(cargo test --release "$@" 2>/dev/null); s=$?; printf '%s\n' "$o" | sed -E '/^running |^$| 0 passed/d; s/; finished in .*//'; return $s; }
(cd reference && t -- --test-threads=1 --nocapture) > reference/tests.out || exit 1
(cd ../../shared/blake3-proof && t -p auth --lib -- --test-threads=1 --nocapture quorum coded skip hypertree) > circuit_tests.out
