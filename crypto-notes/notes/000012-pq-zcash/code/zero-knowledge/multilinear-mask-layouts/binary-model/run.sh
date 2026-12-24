#!/bin/sh
cd "$(dirname "$0")" || exit 1
RUSTFLAGS="-C target-cpu=native" cargo run --release --locked -q > run.out
