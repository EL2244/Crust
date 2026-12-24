#!/usr/bin/env bash
# Runs each row "FLAG SIZE LEMMA VERDICT" of expected.txt, and fails if a verdict differs.
# The rows of size ALL are proofs for any number of sessions. The others are controls on small runs.
# Use: check.sh [JOBS]
set -u
cd "$(dirname "$0")" || exit 2
command -v tamarin-prover >/dev/null || { echo "not run: tamarin-prover is missing"; exit 3; }
export LANG=C.UTF-8

one() {
  if timeout 1800 tamarin-prover handshake.spthy -D="$1" -D="$2" --prove="$3" --derivcheck-timeout=0 +RTS -N2 -M4G -RTS 2>&1 |
    grep -Eq "^  $3 \([a-z-]+\): $4"; then echo "pass $*"; else echo "FAIL $*"; fi
}
export -f one

rows=$(grep -c '^[A-Z]' expected.txt)
out=$(grep '^[A-Z]' expected.txt | xargs -P "${1:-2}" -L 1 bash -c 'one "$@"' one)
echo "$out"
passed=$(grep -c '^pass' <<<"$out")
echo "$passed of $rows rows passed"
[ "$passed" -eq "$rows" ]
