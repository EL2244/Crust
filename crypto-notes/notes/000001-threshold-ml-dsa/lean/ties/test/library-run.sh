#!/bin/bash
# library-run.sh COUNT: compares models of Aeneas's library with Rust, on calls that translations make and that no case of
# model-test makes. It needs rustc, and lake with the project laid as README.md says. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
# No translation may call the model that serves as the control.
find "$here/../Rust" -name '*.lean' -exec cat {} + | tr '\n' ' ' > "$work/translations.txt"
[ -s "$work/translations.txt" ]
if grep -qE 'alloc\.vec\.Vec\.insert\b' "$work/translations.txt"; then
  echo "a translation calls Vec::insert"; exit 1
fi
(cd "${CODE:-$here/../../../code}" && rustc --edition 2024 -O -C overflow-checks=on -o "$work/cases" "$here/library_cases.rs")
"$work/cases" "${1:-200}" > "$work/lines.txt"
cd "$here/.." && lake build -q +Aeneas && lake env lean --run "$here/LibraryRun.lean" "$work/lines.txt"
