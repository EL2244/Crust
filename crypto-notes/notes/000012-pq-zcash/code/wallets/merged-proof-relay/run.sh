#!/bin/sh
# Writes quiet.out, standard.out and tuned.out.
set -e
cd "$(dirname "$0")"
cargo build --release
G=${CARGO_TARGET_DIR:-target}/release/relay-game
for r in reference fetch vouch scatter uncapped never-cut oracle single; do echo "== $r"; "$G" quiet $r 1,2,3,4,5,6,7,8,9,10,11,12; done > quiet.out
{ for r in reference fetch vouch scatter never-cut oracle single; do echo "== $r"; "$G" standard $r 1,2,3,4,5,6; done
  for r in oracle single; do echo "== $r, 7/s"; "$G" standard7 $r 1,2,3,4,5,6; done; } > standard.out
for r in vouch scatter uncapped never-cut; do echo "== $r"; "$G" tuned $r 1,2,3; done > tuned.out
