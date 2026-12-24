#!/bin/sh
set -e; cd "$(dirname "$0")"; export RUSTFLAGS='-C target-cpu=native'; T=${CARGO_TARGET_DIR:-target}/release
cargo build -q --release
"$T/either-order-hosts" > hosts.out
{ grep -m1 'model name' /proc/cpuinfo; "$T/either-order-hosts" time; } > times.out
