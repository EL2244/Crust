#!/bin/sh
# Runs the prototype of the binary-field proof on test shapes, and prints the counts that check_model.py compares.
# A shape is nb,rows,lanes,hiding,salt,binary and then k,d,t,g for each level. A merge is id:child:two:ib:k:shape.
cd "$(dirname "$0")/../../short-proofs/blake3-leaf-proof/hashes" || exit 1
export RUSTFLAGS="-C target-cpu=native" ONCE=1
T=${TARGET:-target}
run() { # features, then the wallet shape and the merges
  f=$1; shift
  cargo build -q --release --features "$f" --target-dir "$T/$f" || exit 1
  echo "features [$f] shapes $*"
  o=$("$T/$f/release/leaf" "$1" 2>/dev/null) || exit 1
  echo "$o" | sed -E 's/ prove .* bytes/ bytes/'
  o=$("$T/$f/release/aggregate" "$@" 2>/dev/null) || exit 1
  echo "$o" | sed -E 's/ prove .* bytes/ bytes/; s/ nnz.*//'
}
A=11,60,2,0,0,0,6,11,16,6,4,9,12,5
run "" 10,50,2,1,8,0,6,10,20,4,4,8,12,3 2:1:0:2:1:$A 3:2:1:2:1:$A 4:2:1:2:1:11,30,3,0,0,1,5,12,14,6,3,10,11,5,3,8,9,4
run "" 10,26,1,1,8,1,5,11,24,4,5,8,10,3 2:1:0:1:2:12,60,2,0,0,1,6,11,30,6,5,9,12,5
A=10,84,2,0,0,0,7,11,16,6,4,9,12,5
run b2b 9,80,1,1,8,0,7,10,20,4,4,8,12,3 2:1:0:2:1:$A 3:2:1:2:1:$A 4:2:1:2:1:10,42,1,0,0,1,6,12,14,6,3,10,11,5,3,8,9,4
A=11,84,1,0,0,0,7,12,16,6,5,9,12,5
run p2,b2b 9,80,1,1,12,0,7,10,20,4,4,8,12,3 2:1:0:2:1:$A 3:2:1:2:1:$A 4:2:1:2:1:11,42,1,0,0,1,6,13,14,6,4,10,11,5,3,8,9,4
