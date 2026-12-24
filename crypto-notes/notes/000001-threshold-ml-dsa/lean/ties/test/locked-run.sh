#!/bin/bash
# locked-run.sh: records one calm view of the crate chain-locked and plays it on the translation (LockedRun.lean), where the
# recorded card, the notarization of form 1 and the finalization of form 2 must agree. Then it plays again with a bit of each value
# of one name changed, and each such run must fail as named. It needs cargo and what fast/run.py needs.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
crates=$(cd "${CODE:-$here/../../../code}/../commonware" && pwd)
copy=$crates/locked/tests/locked_record.rs
[ ! -e "$copy" ] || { echo "$copy exists, and this script would write over it and remove it"; exit 2; }
work=$(mktemp -d)
export LOCKED_RECORD=$work/view.txt FAST_EDITS=$here/fast/keccak.txt
trap 'rm -rf "$work" "$copy"' EXIT
cp "$here/locked_record.rs" "$copy"
(cd "$crates" && cargo test -q --locked -p chain-locked --test locked_record)
play() { # play EXIT TEXT [NAME]: the run must end so, and its last line must match the text
  local s=0 out
  out=$(python3 "$here/fast/run.py" LockedRun "$LOCKED_RECORD" "${@:3}" 2> /dev/null | tail -n 1) || s=$?
  echo "${3:-}: exit $s: $out"
  [ $s = "$1" ] && grep -qE -- "$2" <<< "$out" && echo >> "$work/passed" || touch "$work/failed"
}
play 0 "^agree 3 differ 0 "
play 1 "^stopped: card gave none" record
play 1 "^stopped: calls gave none" calls
play 1 "^stopped: client gave none" card
play 1 "^stopped: holding gave none" holding
play 1 "^stopped: test gave none" vote
play 1 "^agree 1 differ 2 " certificate
[ ! -e "$work/failed" ] && [ "$(grep -c '' "$work/passed")" = 7 ] && echo pass || { echo fail; exit 1; }
