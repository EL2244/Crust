#!/bin/sh
# Builds the prototype and runs the named tests, or all of them. Each writes NAME.out.
cd "$(dirname "$0")" || exit 1
RUSTFLAGS="-C target-cpu=native" cargo build --release --locked -q || exit 1
for t in ${@:-u-keys u-couple u-cost m-keys m-couple m-cost}; do
    { case $t in *-cost) echo "one core of $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ //')";; esac
      ./target/release/circuit-masks $t; } > "$t.out" || exit 1
done
