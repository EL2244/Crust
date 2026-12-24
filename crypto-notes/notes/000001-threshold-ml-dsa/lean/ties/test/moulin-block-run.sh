#!/bin/bash
# moulin-block-run.sh: plays the vectors of the crate moulin-block through the translations of moulin-block, moulin-lines, moulin-unaided,
# moulin-mpc and moulin-core (MoulinBlockRun.lean, built by fast/run.py, with the hash calls of the folder moulin-real and the two
# stand-ins of moulin-block-edits.txt). Then it flips a bit of the inputs of one name at a time, and it spoils one weight in the model
# of a supplied map, and each such run must fail as named. CODE names the folder code if it lies elsewhere. It needs cargo and what
# fast/run.py needs. A whole run takes a quarter of an hour and 10 GB. LATTICE=1 adds the block on the translated lattice
# engine, which takes hours. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "$code" && cargo build -q --release --locked -p kem-bytes --example call --target-dir "$work")
export KEM_CALL=$work/release/examples/call FAST_FIRST=$here/moulin-real FAST_EDITS=$here/moulin-block-edits.txt
play() { # play EXIT TEXT PART [INPUT]: the run must end so, and its output must match the text
  local s=0 out
  out=$(python3 "$here/fast/run.py" MoulinBlockRun "$code/moulin/block/vectors" "${@:3}" 2> /dev/null | tr '\n' ';') || s=$?
  echo "${*:3}: exit $s: $out"
  [ $s = "$1" ] && grep -qE -- "$2" <<< "$out" && echo >> "$work/passed" || touch "$work/failed"
}
whole='^[1-9] signatures verified;lines 103 given 103 differ 0 '
play 0 '^lines 19 given 19 differ 0 ' block
play 1 'given 19 differ 3 .public signs,' block total &
play 1 'given 19 differ 2 .sums, mixer' block inputs &
play 1 'given 19 differ 2 .sums transposed,' block weights &
for part in run wide-run; do play 0 "$whole" $part & done
play 1 'differ [1-9][0-9]* .Offline step 0 from 3,' run block 2 &
play 1 'differ [1-9][0-9]* .Online step 0 to 1,' run message &
printf '== Rust.MoulinMPC.Models.Supplied\n-- text s.onWeights outputs ==> s.onWeights outputs >>= (alloc.vec.Vec.update · 0#usize 0#u64)\n' > "$work/false-map"
FAST_EDITS=$FAST_EDITS:$work/false-map play 1 '^stopped: the block ended;$' run &
plays=9
[ -z "${LATTICE:-}" ] || { plays=10; play 0 "$whole" lattice-run & }
wait
[ ! -e "$work/failed" ] && [ "$(grep -c '' "$work/passed")" = $plays ] && echo pass || { echo fail; exit 1; }
