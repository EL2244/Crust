#!/bin/sh
# Tests, then verifier counts and byte sizes at child rates 2^-6, 2^-5, 2^-4.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native"
cargo test --release -q --no-run || exit 1
cargo build --release -q --bin carry_costs --bin link_costs || exit 1
o=$(cargo test --release -q -- --nocapture --test-threads 1 2>/dev/null) || bad=1
printf '%s\n' "$o" | grep -v -e "^$" -e "^running" -e " 0 passed; 0 failed" -e "has been running" | sed "s/; finished in.*//; s/^\.*//" | grep . > tests.out
for b in 6 5 4; do o=$(cargo run --release -q --bin carry_costs count $b 128 0) || exit 1; printf '%s\n' "$o" | sed "s/ prove .*//; s/ commit .*//"; done > counts.out
# Link shapes with their verifier counts.
o=$(cargo run --release -q --bin link_costs) || exit 1
printf '%s\n' "$o" | grep "|" | sed "s/ | enc .*//" > links.out
exit ${bad:-0}
