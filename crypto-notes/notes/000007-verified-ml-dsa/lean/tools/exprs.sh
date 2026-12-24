#!/bin/sh
# exprs.sh [WORK]: runs Exprs.lean and Stmts.lean on the modules that build.py has built in WORK (or on those in LEAN_PATH), and their output under gcc and clang.
set -e
tools=$(dirname "$(realpath "$0")"); [ -z "$1" ] || export LEAN_PATH=$(realpath "$1")/65
out=$(mktemp -d); trap 'wait; rm -r "$out"' EXIT
print() { (cd "$tools" && lean --run $1.lean) > "$out/$1.c" || { head -n 20 "$out/$1.c"; exit 137; }; }      # no verdict
traps='-std=gnu11 -w -fsanitize=undefined -fsanitize-trap=all'
print Exprs
for cc in ${CCS:-gcc clang}; do $cc $traps -o "$out/e" "$out/Exprs.c" || exit 137; "$out/e"; done
print Stmts
for cc in ${CCS:-gcc clang}; do
  $cc -std=gnu11 -w -O2 -DCHECKED=0 -o "$out/$cc-fast" "$out/Stmts.c" & jobs="$jobs $!"
  $cc $traps -fsanitize=address -ftrivial-auto-var-init=pattern -DCHECKED=1 -o "$out/$cc-checked" "$out/Stmts.c" & jobs="$jobs $!"
done
for job in $jobs; do wait $job || exit 137; done
for cc in ${CCS:-gcc clang}; do "$out/$cc-checked"; "$out/$cc-fast"; done
