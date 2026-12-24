#!/bin/sh
# Builds and runs every timed program of this folder; each writes NAME.out. T is an optional prefix that pins a command to one core.
set -e; cd "$(dirname "$0")"; D=$(mktemp -d); cpu() { grep -m1 'model name' /proc/cpuinfo | sed 's/.*: /cpu: /'; }
for w in 4 16; do gcc -O3 -march=native -DW=$w client.c -o "$D/client$w"; done
gcc -O3 -march=native -DW=16 keyswitch.c -o "$D/keyswitch"; for p in wide binary; do gcc -O3 -march=native $p.c -o "$D/$p"; done
{ cpu; $T "$D/client4"; $T "$D/client16"; } > client.out
for p in keyswitch wide binary; do { cpu; $T "$D/$p"; } > $p.out; done
export RUSTFLAGS="-C target-cpu=native" RAYON_NUM_THREADS=1 CARGO_TARGET_DIR="$D/target"; (cd client-proofs && cargo build --release -q)
{ cpu; for a in "chain 10,49,1,1,8,0,142,6,9,61,14,4,9,34,14" "chain 10,49,1,1,8,0,142,6,11,44,14,4,11,27,14" \
  "refuter 7,49,1,1,8,0,332,6,7,54,12" "refuter 7,49,1,1,8,0,332,6,9,40,12" "verdict 8,49,1,1,8,0,664,6,8,54,12" "verdict 8,49,1,1,8,0,664,6,10,40,12"
do $T "$D/target/release/client-proofs" $a; done; } > client-proofs.out
rm -r "$D"; ! grep BAD *.out
