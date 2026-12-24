#!/bin/sh
# Times on one core at seven settings: the five rows of Section G.3, 32 dead slots beside 128 live ones, and a single wallet.
# PIN is an optional prefix, such as "taskset -c 2".
cd "$(dirname "$0")" || exit
cargo build -q --release || exit
while read -r a; do echo "== $a"; RAYON_NUM_THREADS=1 $PIN target/release/shared_batch $a 2>&1 >/dev/null || exit; done <<END
6 5 20 205 5 17 14 101 6 128 16 2350 0 0 0 1 4
6 5 20 205 5 17 14 101 6 128 128 2350 0 0 0 1 4
6 5 20 205 5 18 14 101 6 128 128 2530 0 0 1 1 4
6 5 20 205 5 18 14 101 6 16 16 2530 0 0 1 1 1
6 5 30 108 4 17 14 101 6 256 32 1605 0 0 0 1 1
6 5 20 205 5 17 14 101 6 160 16 2350 32 0 0 1 4
6 5 20 205 5 17 14 101 6 1 1 2350 0 0 0 1 1
END
