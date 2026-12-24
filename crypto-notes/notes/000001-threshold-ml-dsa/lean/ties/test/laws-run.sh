#!/bin/bash
# laws-run.sh [long]: plays laws of the ties on the crates (../../LAWS.md). For each crate with a file tests/mutants-laws.tsv it runs the
# tests that this list names, in tests/laws.rs or, for private items, among the library's own tests. Then it runs the scripts of
# laws/, which compare values of the models with those of the tests. It needs cargo and the built ties.
# It also tests that the reports on the planted faults, runs/laws*.txt, hold for the source (code/check.sh mutants run CRATE writes them).
# The word long adds the slow tests, which take hours. For a list with a row for the build with no default feature, which the
# tie reads, it also adds a run of the tests in that build.
set -euo pipefail
ties=$(cd "$(dirname "$0")/.." && pwd)
cd "${CODE:-$ties/../../code}/.."
for list in $(find code commonware -name target -prune -o -path '*/tests/mutants-laws.tsv' -print | LC_ALL=C sort); do
  crate=${list%/tests/mutants-laws.tsv} which=(--test laws --)
  [ -e "$crate/tests/laws.rs" ] || which=(--lib -- $(grep -v '^#' "$list" | cut -f6 | sort -u))
  echo "== $crate"
  full=()
  [ "${1:-}" != long ] || { which+=(--include-ignored); full=(FULL=1); }
  out=$(cd "$crate" && env "${full[@]}" cargo test -q --locked "${which[@]}" 2>&1) || { echo "$out"; exit 1; }
  grep '^test result: ok. [1-9]' <<< "$out"
  if [ "${1:-}" = long ] && cut -f5 "$list" | grep -qx none; then
    out=$(cd "$crate" && cargo test -q --locked --no-default-features "${which[@]}" 2>&1) || { echo "$out"; exit 1; }
    grep '^test result: ok. [1-9]' <<< "$out"
  fi
  for report in $(grep -l '^# .*test-mutants' "$crate"/runs/laws*.txt); do
    (cd code && eval "$(head -1 "../$report" | cut -c3-) --check")
  done
done
for script in "$ties"/test/laws/*.sh; do
  echo "== ${script##*/}"
  bash "$script"
done
echo pass
