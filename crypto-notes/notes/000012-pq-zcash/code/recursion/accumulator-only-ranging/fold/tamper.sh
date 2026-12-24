#!/bin/sh
# shape, retry and verdict lines: closed union, evaluation claims, deferred output, two limbs
set -e
cd "$(dirname "$0")"
for s in "MODE=2 NSET=3" "MODE=0 NSET=3" "MODE=1 NSET=2" "MODE=2 NSET=3 LIMB=2"; do
  echo "$s"
  env $s sh build.sh
  out=$(./fold)
  printf '%s\n' "$out" | grep -e ^MODE -e ^list -e ^accepted -e ^worst -e extreme -e ^attacks -e ^hashed
done
