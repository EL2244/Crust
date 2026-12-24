#!/bin/sh
# The prototype's tests in the keyed-data mode; prints keyed/tests.out.
cd "$(dirname "$0")/../../../shared/cell-prototype" || exit 1
export RUSTFLAGS="-C target-cpu=native --cfg keyed" CARGO_TARGET_DIR=${CARGO_TARGET_DIR:-target/keyed}
F=$(mktemp) || exit 1; trap 'f=$(cat "$F"); rm "$F"; [ -z "$f" ] || exit 1' EXIT      # the exit status is 1 if a program or a test fails
t() { { cargo test --release "$@" 2>&1 || echo failed > "$F"; } | grep -E '^test .* \.\.\. |^test result: .* [1-9][0-9]* (passed|failed)|Running tests' | sed -E 's/ \(.*//; s/; 0 ignored.*|; [0-9]+ ignored.*//; s/^ +//'; }
t -p prover --test basic --test keyed -- --test-threads 1
t -p sigrows -p stamp -p cell -p exclusion -p exclusion-proofs -p wirecheck -p end-to-end --no-fail-fast -- --test-threads 1
echo "attacks on real proofs"
{ cargo test --release -p cell --test attacks real -- --nocapture 2>/dev/null || echo failed > "$F"; } | grep -E 'all checks|attacks$' | sort
