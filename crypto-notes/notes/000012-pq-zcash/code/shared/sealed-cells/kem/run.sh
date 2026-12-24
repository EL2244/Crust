#!/bin/sh
# Writes tests.out and cross.out. Needs note 000003 beside this note.
cd "$(dirname "$0")"; export RUSTFLAGS="-C target-cpu=native"; T=${CARGO_TARGET_DIR:-../target}
(cd ../scan || exit; cargo test --test attacks -- --nocapture --test-threads 1 2> /dev/null) | grep . | sed 's/; finished in.*//' > tests.out
cargo build -q --release --bin kem_io 2> /dev/null
cc -O2 -shared -fPIC -o $T/libuc.so ../../uniform-ciphertext/code.c ../../uniform-ciphertext/kem.c
F=$(cd ../scan || exit; cargo metadata --format-version 1 | python3 -c 'import json,sys,os; print(next(os.path.dirname(p["manifest_path"]) for p in json.load(sys.stdin)["packages"] if p["name"] == "fips203"))')
UC_LIB=$(realpath $T/libuc.so) python3 cross.py $(realpath $T/release/kem_io) $F > cross.out
