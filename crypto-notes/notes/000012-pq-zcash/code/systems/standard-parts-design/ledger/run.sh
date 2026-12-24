#!/bin/sh
# run.sh rewrites the .out files but bench.out, in about half an hour on eight cores. run.sh bench rewrites bench.out, on one core.
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native" RUST_MIN_STACK=268435456
F=$(mktemp -u) || exit; trap '[ ! -e $F ] || { rm "$F"; exit 1; }' EXIT      # the exit status is 1 if a program or a test fails
r() { b=$1; shift; cargo run -q --release --manifest-path ../../../shared/sealed-cells/Cargo.toml -p sc-ledger --bin $b -- "$@" 2>/dev/null || touch $F; }
if [ "$1" = bench ]; then
  export RAYON_NUM_THREADS=1 GLIBC_TUNABLES=glibc.malloc.arena_max=1
  { grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'; r bench standard-T ks 1 64 512; r bench standard-1 ks 1 16 64 128 512; } > bench.out
  exit
fi
{ for f in 0 1 T; do r flows standard-$f ks; done; r flows standard-0 ks-plain; r flows standard-T ks standard-1
  for n in 4 8 16; do r flows variant$n-T ks; done; } > flows.out
for f in 0 1 T; do echo "# form $f"; r attacks ideal standard $f; done > attacks.out
for f in 0 1 T; do echo "# form $f"; r attacks forced standard-$f; done > forced.out
r fuzz standard 400 40 > fuzz.out
r vectors standard 40 | python3 ../../sealed-cell-design/ledger/second.py > second.out || touch $F
{ cargo test -q --release --manifest-path ../../../shared/sealed-cells/Cargo.toml -p sc-ledger --test start -- --nocapture --test-threads 1 form_ 2>/dev/null || touch $F; } |
  grep -oE '> .*' > start.out
