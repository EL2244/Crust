#!/bin/sh
set -e; cd "$(dirname "$0")"; export RUSTFLAGS='-C target-cpu=native'; T=${CARGO_TARGET_DIR:-target}/release
cargo build -q --release
"$T"/twice-shifted-hosts 4000 > hosts.out
