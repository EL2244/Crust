#!/bin/sh
# Builds and tests the crate, and writes native.out (results) and times.out (times and memory).
# RUN is an optional prefix for each timed command, such as "taskset -c 2".
cd "$(dirname "$0")" || exit 1
cargo test --release --locked --quiet || exit 1
cargo build --release --locked --quiet || exit 1
P=${CARGO_TARGET_DIR:-target}/release/prime-native
echo "One core of:$(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)" > times.out
{
    for design in prime recursive; do
        $RUN "$P" epoch $design streamed || exit 1
        $RUN "$P" epoch $design streamed 20 || exit 1
        $RUN "$P" epoch $design plain || exit 1
    done
    $RUN "$P" validator || exit 1
    $RUN "$P" validator > /dev/null || exit 1
    $RUN "$P" validator > /dev/null || exit 1
    $RUN "$P" randomness || exit 1
} > native.out 2>> times.out
