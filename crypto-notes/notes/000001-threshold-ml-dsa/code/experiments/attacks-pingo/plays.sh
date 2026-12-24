#!/usr/bin/env bash
# Runs the plays in tests/NAME.rs on the crates as built, the long ones too, and compares what they print with
# outputs/NAME.out.
#
# Use: plays.sh [--write] [NAME...]      with no NAME, each play that has a stored output
set -eu -o pipefail
here=$(cd "$(dirname "$0")" && pwd)
cd "$here/../.."
export RUST_MIN_STACK=33554432 # key generations nest on the worker threads
write=0
if [ "${1:-}" = --write ]; then write=1; shift; fi
# shellcheck disable=SC2046
[ "$#" -gt 0 ] || set -- $(find "$here/outputs" -name '*.out' | sed 's|.*/||; s|\.out$||' | sort)
[ "$#" -gt 0 ] || { echo "no play has a stored output" >&2; exit 2; }
log=$(mktemp)
trap 'rm -f "$log" "$log.out"' EXIT
failed=0
for name in "$@"; do
  if ! cargo test --locked --release -p attacks-pingo --test "$name" -- --include-ignored --nocapture --test-threads=1 \
    >"$log" 2>&1; then
    tail -n 40 "$log"
    echo "$name FAIL"
    failed=1
    continue
  fi
  sed -n 's/^play: //p' "$log" >"$log.out"
  if [ $write = 1 ]; then
    mkdir -p "$here/outputs"
    cp "$log.out" "$here/outputs/$name.out"
    echo "$name written"
  elif diff "$here/outputs/$name.out" "$log.out"; then
    echo "$name pass"
  else
    echo "$name FAIL"
    failed=1
  fi
done
exit $failed
