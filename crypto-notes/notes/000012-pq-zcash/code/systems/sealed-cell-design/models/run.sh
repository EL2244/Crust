#!/bin/sh
# Rewrites every .out file of this folder. About twenty minutes on eight cores.
set -e
cd "$(dirname "$0")"
r() { m=$1; shift; cargo run -q --release --manifest-path $m/Cargo.toml -- "$@"; }
r relay 32 > relay.out
for part in worlds clauses retries; do r wallet $part > wallet_$part.out; done
python3 fork_choice.py > fork_choice.out
python3 release_timing.py > release_timing.out
