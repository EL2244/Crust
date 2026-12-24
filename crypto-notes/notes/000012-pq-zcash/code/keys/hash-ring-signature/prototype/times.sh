#!/bin/sh
# The runs behind times.out, one line each. Pin the script to one idle core, as in: taskset -c 2 sh times.sh
# An argument N makes only the N-th run. The tables of 2^26 rows need 6 GB of memory.
cd "$(dirname "$0")"
export RUSTFLAGS="-C target-cpu=native"
n=0
while read -r args; do
    n=$((n + 1))
    [ -z "$1" ] || [ "$1" = $n ] || continue
    cargo run -q --release -- $args
done <<EOF
time 201 s R 4 1 4 1 4 256
time 201 s R 32 1 32 1 10 256
time 201 s R 52 2 52 1 16 256
time 201 s R 46 2 46 2 20 256
time 41 s R 46 2 75 3 26 256
time 201 f R 4 1 4 1 4 256
time 201 f R 32 1 32 1 10 256
time 201 f R 52 2 52 1 16 256
time 201 f R 46 2 46 2 20 256
time 41 f R 46 2 75 3 26 256
time 201 s D 22 2 32 3 20 256
time 201 s S 22 2 32 3 20 256
time 41 s D 46 2 75 3 25 256
time 41 s D 46 2 75 3 26 256
time 41 s S 46 2 75 3 26 256
time 201 f D 22 2 32 3 20 256
time 201 f S 22 2 32 3 20 256
time 41 f D 46 2 75 3 26 256
time 41 f S 46 2 75 3 26 256
wallet
pass-p2
EOF
