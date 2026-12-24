#!/bin/sh
# Accepted slots, verifier calls and upload bytes at eight settings.
# The last three have 16 defectors in groups of 8, 16 in groups of one, and 32 further slots that are silent from the start.
cd "$(dirname "$0")" || exit
cargo build -q --release || exit
while read -r a; do echo "== $a"; cargo run -q --release -- $a 2>/dev/null || exit; done <<END
6 5 20 205 5 17 14 101 6 128 16 2350 0 0 0 1 4
6 5 20 205 5 17 14 101 6 128 128 2350 0 0 0 1 4
6 5 20 205 5 18 14 101 6 128 128 2530 0 0 1 1 4
6 5 20 205 5 18 14 101 6 16 16 2530 0 0 1 1 1
6 5 30 108 4 17 14 101 6 256 32 1605 0 0 0 1 1
6 5 20 205 5 17 14 101 6 128 16 2350 16 8 0 0 2
6 5 20 205 5 18 14 101 6 128 128 2530 16 8 1 1 3
6 5 20 205 5 17 14 101 6 160 16 2350 32 0 0 1 4
END
