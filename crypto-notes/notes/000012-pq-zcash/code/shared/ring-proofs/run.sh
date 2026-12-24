#!/bin/sh
# Runs the tests, and writes shapes.out, sizes.out and times.out.
set -e
cd "$(dirname "$0")"
cargo test --release
python3 shapes.py > shapes.out
cargo run -q --release --bin sizes > sizes.out
{ grep -m1 "model name" /proc/cpuinfo; cargo run -q --release --bin times; } > times.out
