#!/bin/sh
# Runs the tests of the prototype's ledger crates and keeps the lines that count attacks, checks, cells and states; prints tests.out.
cd "$(dirname "$0")/../../shared/cell-prototype" || exit 1
export RUSTFLAGS="-C target-cpu=native"
F=$(mktemp) || exit 1; trap 'f=$(cat "$F"); rm "$F"; [ -z "$f" ] || exit 1' EXIT      # the exit status is 1 if a program or a test fails
t() { cargo test -q "$@" -- --test-threads 1 --nocapture 2> /dev/null || echo failed > "$F"; }
keep() { grep -oE '[0-9]+ (attacks|checks)$|tried [0-9].*|exhaustive .*|random: .*|mutation .*|test result.*' | sed 's/; [0-9]* ignored.*//' | sort; }
echo "# cell: attacks, with ideal and with real proofs"; t -p cell --test attacks | keep
echo "# cell: flows"; t -p cell --test flows | keep
echo "# exclusion: model check"; t -p exclusion --test model_check | keep
echo "# exclusion: circuits, and a chain with real proofs"; t -p exclusion --test gadgets | keep; t -p exclusion-proofs --test chain | keep
echo "# end to end, under each KEM"; t -p end-to-end --lib | keep; t -p end-to-end --lib --features mk | keep
