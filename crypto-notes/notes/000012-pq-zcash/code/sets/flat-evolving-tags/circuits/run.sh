#!/bin/sh
# Exhaustive tests and gate counts of the slot and catch-up circuits.
cd "$(dirname "$0")" && B=$(mktemp) && rustc -O --edition 2021 -o "$B" main.rs || exit 1
trap 'rm "$B"' EXIT
for q in 0 1 2 3; do "$B" test $q || exit 1; done
for a in "slot 1308 30 16" "slot 1308 36 22" "catchup 1 16 0" "catchup 1 22 0" "catchup 3 16 0" "catchup 3 22 0" "catchup 8 16 0" "catchup 6 22 0" "catchup 7 17 1" "catchup 5 23 1"; do "$B" $a || exit 1; done
