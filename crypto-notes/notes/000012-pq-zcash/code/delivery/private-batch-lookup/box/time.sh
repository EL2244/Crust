#!/bin/sh
# times of Build and of a pass, on random tables of the shapes of Section 8, for batches of 16 clients on one core: sh time.sh after run.sh
# Each line is the middle one of three runs, by the server's time. The client's times are for the key set, asking and decoding.
cd "$(dirname "$0")" || exit 1
O=${OUT:-build}
one(){ "$O/table" "$@" 2>&1 | grep -m 3 '^build\|^server\|^g ' | sort | tr '\n' '|'; echo; }
t(){ n=$1; shift; echo "$n: $(for i in 1 2 3; do one "$@"; done | sed -E 's/.*server ms a client ([0-9.]+).*/\1 &/' | sort -n | sed -n '2s/^[^ ]* //p')"; }
grep -m1 'model name' /proc/cpuinfo | sed 's/.*: //'
t "Tags at 3" 0 6784 768 16 64 56 4 16 1;   t "Bodies at 3" 0 19200 16384 2048 4 4 4 16 1;  t "Words at 3" 0 4096 2048 2048 8 8 4 16 1
t "Tags at 10" 0 22784 896 16 128 120 4 16 1; t "Bodies at 10" 0 29568 32768 2048 4 4 4 16 1; t "Words at 10" 0 16384 2048 2048 8 8 4 16 1
