#!/bin/bash
# suite.sh DIR: Aeneas with and without edits.sh on the one-file tests of its repository that are for Lean. DIR is what tools.sh wrote.
# Both have to end alike and to write the same files.
set -uo pipefail
d=$(cd "$1" && pwd) && cd "$d"/aeneas && tmp=$(mktemp -d) || exit; trap 'rm -rf "$tmp"' EXIT; same=0 bad=0
option() { sed -nE "s/^\/\/@ *(\[[a-z,-]*lean[a-z,-]*\] *)?$1//p" "$f"; }
for f in tests/src/*.rs; do
  name=$(basename "$f" .rs | tr - _)
  grep -qE '^//@ *(\[[a-z,-]*lean[a-z,-]*\] *)?skip' "$f" && continue
  "$d"/bin/charon rustc --preset=aeneas --sysroot default $(option charon-args=) --dest-file "$tmp"/"$name".llbc -- "$f" --crate-name="$name" \
    --crate-type=rlib --edition=2021 -Awarnings > /dev/null 2>&1 || { echo "not run: $name"; continue; }
  for a in aeneas aeneas-unpatched; do
    mkdir -p "$tmp"/$a/"$name"; "$d"/bin/$a -backend lean -dest "$tmp"/$a/"$name" $(option aeneas-args=) -checks -sequential -abort-on-error "$tmp"/"$name".llbc > /dev/null 2>&1
    echo $? > "$tmp"/$a/"$name"/status
  done
  if diff -r "$tmp"/aeneas{,-unpatched}/"$name" > /dev/null; then same=$((same + 1)); else echo "differs: $name"; bad=1; fi
done
echo "suite.sh: $same tests give the same, $(cat "$tmp"/aeneas/*/status | grep -cx 0) of them translate"; exit $((bad || !same))
