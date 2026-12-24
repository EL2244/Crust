#!/bin/sh
# Builds the device signer on the host in several memory layouts and checks it against the reference code.
set -e; cd "$(dirname "$0")"; B=${B:-$PWD/build}; mkdir -p "$B"
ref() { cargo run -q --release --manifest-path ../reference/Cargo.toml -- "$@"; }
ref vectors 50 > "$B/vectors.txt"
for s in 87 65; do
  for o in "4 4 1 0 1 0" "4 4 0 0 1 0" "3 3 0 1 1 0" "3 3 0 1 2 1" "0 3 0 1 2 0"; do
    set -- $o; ref matrix $s $1 > "$B/matrix.h"
    cc -O2 -w -fno-strict-aliasing -I"$B" -DAHDR='"matrix.h"' -DSET=$s -DSH=1 -DAFL=$1 -DWB=$2 -DROW=$3 -DSR=$4 -DPASSES=$5 -DACHK=$6 test.c -o "$B/test"
    "$B/test" < "$B/vectors.txt"
  done
done
