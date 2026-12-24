#!/bin/bash
# run.sh MATHLIB [BUILD]: builds the program and prints what plays.out holds. The sections run side by side.
set -e; cd "$(dirname "$0")"; out=${2:-$(mktemp -d)}; python3 build.py "$1" "$out"; ulimit -s 1000000
parts=(settings plays stream "faults LOSS ONCE CONSENT KEYS" "faults HUSH SHOW TOLD" "faults LIVE QUIET" bad twice lost $(seq -f "random,%g" 0 10 50) "clash "{0..5} "clash-stream "{0..5})
printf '%s\n' "${parts[@]}" | xargs -P ${JOBS:-6} -I{} bash -c 'a="{}"; case $a in random,*) s=${a#*,}; a="random $s $((s + 10))";; esac; "$0/plays" $a > "$0/{}.txt"' "$out"
show() { echo "$1"; shift; for p in "$@"; do cat "$out/$p.txt"; done; }
show "Settings" settings
show "Scripted plays, archive engine" plays
show "Scripted plays, streaming engine" stream
show "Faults: game, fault (play)" "faults LOSS ONCE CONSENT KEYS" "faults HUSH SHOW TOLD" "faults LIVE QUIET"
show "Bad wallets" bad
show "Approvals and payments that do not match" twice
show "Plays that the program loses" lost
show "Random plays" $(seq -f "random,%g" 0 10 50)
show "The list of std_run, archive engine: ill-formed calls, collisions, small values, failed decapsulations, cycles" "clash "{0..5}
show "The list of std_run, streaming engine" "clash-stream "{0..5}
