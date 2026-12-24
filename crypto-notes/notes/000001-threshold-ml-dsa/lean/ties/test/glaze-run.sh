#!/bin/bash
# glaze-run.sh: records three runs of the crate glaze (5 of 7 on ML-DSA-65, plain and centred, 5 of 5 on ML-DSA-87) and plays each signer and the
# coordinator on the translation, where all 438 results must agree. Then it plays some again with a bit of each input of one name
# changed, and each must fail as named. It needs cargo and what fast/run.py needs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
copy=$code/glaze/core/tests/glaze_record.rs
[ ! -e "$copy" ] || { echo "$copy exists, and this script would write over it and remove it"; exit 2; }
GLAZE_RECORD=$(mktemp -d)
export GLAZE_RECORD FAST_EDITS=$here/fast/keccak.txt:$here/glaze-proof-edits.txt
trap 'rm -rf "$GLAZE_RECORD" "$copy"' EXIT
cp "$here/glaze_record.rs" "$copy"
(cd "$code" && cargo test -q --release --locked -p glaze --test glaze_record)
play() { # play EXIT TEXT FILE [NAME]: the run must end so, and its last line must match the text
  local s=0 out
  out=$(python3 "$here/fast/run.py" GlazeRun "${@:3}" 2> /dev/null | tail -n 1) || s=$?
  echo "$(basename "$3") ${4:-}: exit $s: $out" | tee -a "$GLAZE_RECORD/out"
  [ $s = "$1" ] && grep -qE -- "$2" <<< "$out" && echo >> "$GLAZE_RECORD/passed" || touch "$GLAZE_RECORD/failed"
}
at=$GLAZE_RECORD/ML-DSA-65
play 1 "^stopped: combine gave none$" $at-5.txt message
for f in "$GLAZE_RECORD"/*.txt; do play 0 "^agree [0-9]+ differ 0 " "$f" & done
play 1 "^stopped: combine gave none$" $at-5.txt responses &
play 1 "^agree 22 differ 1 " $at-4.txt share &
play 1 "^agree 7 differ 16 " $at-4.txt pairs &
# The table of the prover has no answer on changed arguments, and the stand-in panics.
for name in kappa coins; do play 1 "^stopped: panic$" $at-4.txt $name & done
play 1 "^agree 13 differ 1 .name" $GLAZE_RECORD/centred-5.txt file &
play 1 "^stopped: shape differs$" $at-4.txt phi &
wait
[ "$(awk '$2 == ":" {n += $6} END {print n}' "$GLAZE_RECORD/out")" = 438 ] &&
  [ ! -e "$GLAZE_RECORD/failed" ] && [ "$(grep -c '' "$GLAZE_RECORD/passed")" = 26 ] && echo pass || { echo fail; exit 1; }
