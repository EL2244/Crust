#!/bin/bash
# glaze-proof-run.sh: records leaves, commitments, proofs and verdicts of the crate glaze-proof at both levels, plays them on the
# translated prover and verifier, and plays them again with one bit of the rotation or of the block's seed changed, which must
# fail. It needs cargo and what fast/run.py needs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
copy=$code/glaze/proof/tests/glaze_proof_record.rs
[ ! -e "$copy" ] || { echo "$copy exists, and this script would write over it and remove it"; exit 2; }
GLAZE_RECORD=$(mktemp)
export GLAZE_RECORD FAST_EDITS=$here/fast/keccak.txt:$here/glaze-proof-edits.txt
trap 'rm -f "$GLAZE_RECORD" "$copy"' EXIT
cp "$here/glaze_proof_record.rs" "$copy"
(cd "$code" && cargo test -q --locked -p glaze-proof --test glaze_proof_record)
play() { # play EXIT TEXT [NAME]: the run must end so, and its last line must start with the text
  local s=0 out
  out=$(python3 "$here/fast/run.py" GlazeProofRun "$GLAZE_RECORD" "${@:3}" 2> /dev/null | tail -n 1) || s=$?
  echo "exit $s: $out"
  [ $s = "$1" ] && grep -q -- "^$2" <<< "$out"
}
play 0 "agree 20 differ 0 "
play 1 "agree 12 differ 8 " rotation
play 1 "agree 14 differ 6 " "block seed"
echo pass
