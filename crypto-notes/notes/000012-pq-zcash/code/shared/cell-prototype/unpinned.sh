#!/bin/sh
# Proof lengths of the wallet, pair and block shapes with and without the pin; prints unpinned.out.
cd "$(dirname "$0")" || exit 1
RUSTFLAGS="-C target-cpu=native" cargo run -q --release --bin unpinned \
  10,50,1,1,8,1,224,6,12,41,19,4,11,17,20/43,351,4@1 \
  12,52,1,0,0,1,416,6,14,40,20,5,13,15,21/90,697,4@5 \
  11,52,1,0,0,1,440,6,14,35,21,4,12,17,19/82,684,3@6 2> /dev/null
