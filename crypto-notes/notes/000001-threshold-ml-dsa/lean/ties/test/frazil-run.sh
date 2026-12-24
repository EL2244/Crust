#!/bin/bash
# frazil-run.sh: plays the four runs of code/frazil/vectors/runs.txt on the translation (FrazilRun.lean,
# built by fast/run.py, with the hash calls of the folder moulin-real), where all 16 values must agree and the tested premises on shapes
# must hold, and all runs of vectors/late.txt, sealed.txt, levers.txt and coverings.txt. Then it flips a bit of the seeds of one purpose and
# party at a time, and it spoils seven of the tested premises, and each such run must fail as named. A sealed key reads no fresh bytes at Commit, so this flip must change nothing.
# CODE names the folder code if it lies elsewhere. It needs what fast/run.py needs. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export FAST_FIRST=$here/moulin-real FAST_EDITS=$here/fast/keccak.txt:$here/moulin-block-edits.txt:$here/frazil-edits.txt
play() { # play EXIT TEXT ARGUMENTS: the run must end so, and its last line must match the text
  local s=0 out
  out=$(python3 "$here/fast/run.py" FrazilRun "$code/frazil/vectors/${VECTORS:-runs}.txt" "${@:3}" 2> /dev/null | tail -n 1) || s=$?
  echo "${*:3}: exit $s: $out"
  [ $s = "$1" ] && grep -qE -- "$2" <<< "$out" && echo >> "$work/passed" || touch "$work/failed"
}
spoil() { # spoil OLD NEW TEXT ARGUMENTS: the same after an edit of the test
  printf '== FrazilRun\n-- text %s ==> %s\n' "$1" "$2" > "$work/$BASHPID"
  FAST_EDITS=$FAST_EDITS:$work/$BASHPID play 1 "${@:3}"
}
small="Three 3 3 1 keccak short"
play 0 "^agree 4 differ 0 " Three 3 4 1 aes long # alone, since it builds the program
for row in "$small" "Two 3 3 1 aes short" "Two 5 7 2 keccak long"; do play 0 "^agree 4 differ 0 " $row & done
for row in "Three 3 4 1 aes short-late" "Two 3 3 1 keccak short-late"; do VECTORS=late play 0 "^agree 4 differ 0 " $row & done
for row in "Three 3 4 1 aes long-all" "Three 3 3 1 keccak short-all" "Two 5 7 2 keccak short-named" "Two 3 3 1 aes short-all" \
  "Three 3 4 1 aes short-named-late"; do VECTORS=sealed play 0 "^agree 4 differ 0 " $row & done
wait
for row in "Three 3 4 1 aes long-31" "Two 3 3 1 keccak long-31" "Three 3 3 1 aes long-5" "Two 3 4 1 aes long-4" "Three 5 7 2 keccak long-27" \
  "Two 5 7 2 aes long-1" "Three 5 5 2 aes short-27" "Two 3 4 1 aes short-9"; do VECTORS=levers play 0 "^agree 3 differ 0 " $row & done
wait
for row in "Two 5 6 2" "Three 7 9 3" "Three 5 9 3" "Two 5 9 3"; do VECTORS=coverings play 0 "^agree 2 differ 0 " $row aes short-run & done
wait
VECTORS=coverings play 1 "^agree 0 differ 2 " Three 5 9 3 aes short-run second 1 &
VECTORS=coverings play 1 "^agree 0 differ 2 " Two 5 9 3 aes short-run move 4 &
VECTORS=coverings spoil "accepts r true g.1 128" "accepts r true g.1 129" "^stopped: premise fails: Accepts$" Three 5 9 3 aes short-run &
VECTORS=coverings spoil "else 0) * 1280) q" "else 1) * 1280) q" "^stopped: premise fails: Masked$" Two 5 9 3 aes short-run &
VECTORS=coverings spoil "sized z.cells (2 ^ z.m)" "sized z.cells (2 ^ (z.m - 1))" "^stopped: premise fails: FitMade.kits$" Three 5 9 3 aes short-run &
wait
VECTORS=sealed play 1 "^agree 0 differ 4 " $small-all lasting 0 &
VECTORS=sealed play 1 "^agree 1 differ 3 " $small-all salt 2 &
VECTORS=sealed play 0 "^agree 4 differ 0 " $small-all noise 0 &
VECTORS=levers play 1 "^agree 0 differ 3 " Three 3 3 1 aes long-5 salt 0 &
VECTORS=levers spoil "c % z.n == r.me.val ||" "c % z.n == z.n ||" "^stopped: premise fails: Took.added$" Three 3 3 1 aes long-5 &
VECTORS=sealed spoil "r.firm.isNone" "r.firm.isSome" "^stopped: premise fails: Took.loose$" $small-all &
spoil "| 1 => [(l.bits.1, 134)]" "| 1 => [(l.bits.1, 135)]" "^stopped: premise fails: Serves.reads 1$" $small &
play 1 "^agree 0 differ 4 " $small keygen 0 &
play 1 "^agree 1 differ 3 " $small own 1 &
play 1 "^agree 1 differ 3 " $small salt 2 &
play 1 "^agree 1 differ 3 " Two 3 3 1 aes short noise 0 &
spoil "(holds r z.m (z.inSlot z.kits s))" "(holds r z.m (z.inSlot z.kits s + 1))" "^stopped: premise fails: Took.kits$" $small &
wait
[ ! -e "$work/failed" ] && [ "$(grep -c '' "$work/passed")" = 40 ] && echo pass || { echo fail; exit 1; }
