#!/bin/sh
# Prints filter.out.
cd "$(dirname "$0")/filter" || exit 1
for a in test "build 614400" "build 61440000" "client 61440000 32" "client 61440000 4096"; do cargo run -q --release -- $a || { rm -rf data; exit 1; }; done
rm -r data
