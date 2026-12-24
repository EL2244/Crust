#!/bin/sh
# Prints attacks.out: the number of named checks, then each attack with the checks that stop it, on ideal and on real proofs.
cd "$(dirname "$0")" || exit 1; export RUSTFLAGS="-C target-cpu=native"
for t in coverage ideal real; do echo "# $t"; o=$(cargo test -q --release --test attacks -- --nocapture --exact $t 2> /dev/null) || exit 1; printf '%s\n' "$o" | grep -E ': all checks|^[0-9]+ (checks|attacks)' | LC_ALL=C sort; done
