#!/bin/bash
# graupel-run.sh: records the engine's answers for code/graupel/core/vectors/run.txt, plays that run on the translation,
# and plays it again with one bit of a seed changed, which must show a differing reply in round 1. It needs cargo and
# what fast/run.py needs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
copy=$code/graupel/core/tests/graupel_record.rs
[ ! -e "$copy" ] || { echo "$copy exists, and this script would write over it and remove it"; exit 2; }
GRAUPEL_RECORD=$(mktemp -d)
export GRAUPEL_RECORD FAST_EDITS=$here/fast/keccak.txt:$here/graupel-edits.txt
trap 'rm -rf "$GRAUPEL_RECORD" "$copy"' EXIT
cp "$here/graupel_record.rs" "$copy"
(cd "$code" && cargo test -q --release --locked -p graupel --test graupel_record)
play() { python3 "$here/fast/run.py" GraupelRun "$code/graupel/core/vectors/run.txt" "$@" 2>&1; }
out=$(play) || { tail -n 20 <<< "$out"; exit 1; }
grep '^agree ' <<< "$out"
grep -q '^agree 47 differ 0 ' <<< "$out" || { echo "not all 47 values were compared"; exit 1; }
if out=$(play seed 3); then echo "the control passed"; exit 1; fi
grep -qx 'round 1: agree 6 differ 1' <<< "$out" || { echo "the control showed no differing value"; tail -n 20 <<< "$out"; exit 1; }
echo pass
