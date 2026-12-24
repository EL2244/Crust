#!/bin/sh
# Tests, then means.out and times.out
set -e; cd "$(dirname "$0")"; export RUSTFLAGS='-C target-cpu=native'; T=${CARGO_TARGET_DIR:-target}/release
cargo test -q --release; cargo build -q --release
cc -Iinclude tests/c_api.c "$T/libshifted_keys.a" -lpthread -ldl -lm -o "$T/c_api"; "$T/c_api"
{ "$T/shifted-keys" means 50000; "$T/many" means 50000; } > means.out
{ grep -m1 'model name' /proc/cpuinfo; "$T/shifted-keys" time 1000; "$T/many" time 1000; } > times.out
