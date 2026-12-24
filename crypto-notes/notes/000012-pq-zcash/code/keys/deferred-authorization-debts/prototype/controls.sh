#!/bin/sh
# controls.sh DIR: for each check that is a row of a relation, lays out the circuits without it and runs the theft with real proofs
bin=${CARGO_TARGET_DIR:-$(dirname "$0")/target}/release
[ -x "$bin/lay" ] || { echo "run cargo build --release first" >&2; exit 1; }
for d in $(ls -d "$1"/debts/without-* | sort -t- -k2 -V); do
  ids=$(cd "$d" && find . -name 'p.*' -type f | cut -c5-)
  "$bin/lay" "$d" debts $ids > /dev/null
  for f in "$1"/debts/?.* "$1"/debts/sizes; do [ -e "$d/${f##*/}" ] || ln -s "../${f##*/}" "$d"; done
  "$bin/thefts" "$d" real "${d##*-}"
done
