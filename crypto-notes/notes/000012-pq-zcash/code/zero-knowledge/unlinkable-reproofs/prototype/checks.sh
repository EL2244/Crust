#!/bin/sh
# The output of the binary run without times and without figures that follow the proof length, then the digest on a constant tape.
cd "$(dirname "$0")" || exit 1
export RUSTFLAGS="-C target-cpu=native"
T=1:2:1:0:20:12,51,1,1,9,0,480,6,12,56,19,5,12,28,18
cargo run -q --release --bin run -- $T 2>/dev/null | sed -E -e '/ ms$/d' -e '/^mean object/d' -e '/^equal words/d' -e 's/^damaged objects [0-9]+,/damaged objects:/'
DET=1 cargo run -q --release --bin run -- $T 2>/dev/null
