#!/bin/sh
# run.sh rewrites the .out files but bench.out, in about half an hour on eight cores. run.sh bench rewrites bench.out, on one core.
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native" RUST_MIN_STACK=268435456
F=$(mktemp -u) || exit; trap '[ ! -e $F ] || { rm "$F"; exit 1; }' EXIT      # the exit status is 1 if a program or a test fails
r() { b=$1; shift; cargo run -q --release --manifest-path ../../../shared/sealed-cells/Cargo.toml -p sc-ledger --bin $b -- "$@" 2>/dev/null || touch $F; }
if [ "$1" = bench ]; then
  { grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'; RAYON_NUM_THREADS=1 GLIBC_TUNABLES=glibc.malloc.arena_max=1 r bench sealed l34 1 64 512 1536; } > bench.out
  exit
fi
{ for k in l34 mk mks d87; do r flows sealed $k; done; r flows sealed l34 sealed19; } > flows.out
r attacks ideal sealed > attacks.out
r attacks forced sealed > forced.out
r fuzz sealed 400 40 > fuzz.out
r vectors sealed 40 | python3 second.py > second.out || touch $F
{ cargo test -q --release --manifest-path ../../../shared/sealed-cells/Cargo.toml -p sc-ledger --test start -- --nocapture --test-threads 1 sealed 2>/dev/null || touch $F; } |
  grep -oE '> .*' > start.out
