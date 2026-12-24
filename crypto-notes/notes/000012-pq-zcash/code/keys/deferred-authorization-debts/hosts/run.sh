#!/bin/sh
set -e; cd "$(dirname "$0")"; export RUSTFLAGS='-C target-cpu=native'; T=${CARGO_TARGET_DIR:-target}/release
cargo build -q --release
"$T/debt-hosts" 8000 > hosts.out
