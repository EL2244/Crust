#!/bin/sh
# Prints run.out: the test suites, a short model check, hash calls and path lengths.
cd "$(dirname "$0")" || exit 1
export LC_ALL=C
export RUSTFLAGS="-C target-cpu=native"
o=$(cargo test -q -- --nocapture --test-threads 1 2>/dev/null) || bad=1
printf '%s\n' "$o" | grep -E '^\.*(ok \[|mutation|no safety|present|test result: .* [1-9][0-9]* passed)' | sed -E 's/^\.+//; s/; 0 ignored.*//'
o=$(cargo test -q --test model_check exhaustive -- --nocapture 2>/dev/null) || bad=1
printf '%s\n' "$o" | grep distinct | sort
o=$(cargo test -q --test model_check random_runs -- --nocapture 2>/dev/null) || bad=1
printf '%s\n' "$o" | grep random:
cargo run -q --release --bin calls 2>/dev/null || bad=1
o=$(cargo run -q --release --bin bench_native 193000 1930000 5800000 2>/dev/null) || bad=1
printf '%s\n' "$o" | grep -oE '^keys [0-9]+|depth [0-9.]+|packed [0-9]+( B)?' | paste -s
exit ${bad:-0}
