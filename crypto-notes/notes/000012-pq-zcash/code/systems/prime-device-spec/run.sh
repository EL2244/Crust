#!/bin/sh
# Builds the crates, runs the tests and writes every .out file but figures.out.
cd "$(dirname "$0")" || exit 1
cargo test --locked || exit 1
for b in lies thefts faults sizes vectors; do cargo run -q --locked --release --bin $b > $b.out || exit 1; done
cargo run -q --locked --release --bin proved -- real > proved.out
