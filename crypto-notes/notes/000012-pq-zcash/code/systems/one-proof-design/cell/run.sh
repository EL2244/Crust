#!/bin/sh
# Writes counts.out and tests.out. Needs what shared/cell-prototype needs.
cd "$(dirname "$0")" || exit; export RUSTFLAGS="-C target-cpu=native"
cargo build -q --release --locked || exit 1
cargo run -q --release --locked -- counts > counts.out || exit 1
cargo test -q --release --locked --test flows --test attacks --test file --no-run || exit 1
for t in flows attacks file; do cargo test -q --release --locked --test $t -- --nocapture --test-threads 1 | grep -v '^$\|^running\|^\.*$' | sed 's/^\.//; s/; finished.*//'; done > tests.out
! grep -q FAILED tests.out && [ $(grep -c '^test result: ok' tests.out) = 3 ]
