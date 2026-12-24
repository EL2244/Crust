#!/bin/bash
# glaze-lasting-run.sh: records nine runs in the full form and at rows of the table (glaze-lasting-levers once in each class, on rows 148,
# 211 and 207; glaze-lasting on rows 207 and 148, and on a tossed key) and set-ups of both
# crates among four parties in a small form. It plays each party and the coordinator on the translation, where all 12,158 results must
# agree. A run goes from the test of the key and the load through a pool to a signature and a call that meets changed requests, then pools
# that meet changed replies, and a pool in which one party is marked on a false tag. Then it plays some again with a bit of each input of
# one name changed, or with a changed model or translated line, and each must fail as named.
# No call is answered from the record. Load::fresh gives the number of the load. The hash calls of moulin-core run their translated bodies
# (moulin-real) in place of their models, and so do five strings of the tossed form. The set-ups run on the plain engine of the tests,
# written in the Lean file. Each other outside call panics. Both Keccak permutations are computed in C, Vec::resize grows in place, and one
# constant of glaze-proof is given by value. The keys and stores of the nine runs are dealt by test code, under a pass of the file that
# was not run, so key generation, the trials and the lattice engine are not played, and neither are a party's calls after it cheats.
# It needs cargo and what fast/run.py needs, takes ten to twenty processor-hours, and runs JOBS plays side by side. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
GLAZE_RECORD=$(mktemp -d)
work=$GLAZE_RECORD copies=()
export GLAZE_RECORD FAST_FIRST=$here/moulin-real FAST_EDITS=$here/fast/keccak.txt:$here/glaze-proof-edits.txt:$here/moulin-block-edits.txt
trap 'rm -rf "$work" "${copies[@]}"' EXIT
for kind in lasting levers; do
  crate=lasting-$kind && crate=${crate%-lasting} copy=$code/glaze/$crate/tests/glaze_lasting_record.rs
  [ ! -e "$copy" ] || { echo "$copy exists, and this script would write over it and remove it"; exit 2; }
  copies+=("$copy")
  sed -E -e "/ \/\/ (levers|lasting)$/{/ \/\/ $kind$/!d}" -e "s/glaze_lasting_levers/glaze_${crate/-/_}/g" \
    "$here/glaze_lasting_record.rs" > "$copy"
  (cd "$code" && cargo test -q --release --locked -p "glaze-$crate" --test glaze_lasting_record)
done
play() { # play EXIT TEXT FILE [NAME]: the run must end so, and its output must match the text
  local s=0 out
  out=$(python3 "$here/fast/run.py" GlazeLastingRun "$work/$3.txt" "${@:4}" 2> /dev/null | tr '\n' ' ') || s=$?
  echo "$3 ${*:4}${changed:-}: exit $s: $out" | tee -a "$work/out"
  [ $s = "$1" ] && grep -qE -- "$2" <<< "$out" && echo >> "$work/passed" || touch "$work/failed"
}
beside() { while [ "$(jobs -rp | grep -c '')" -ge "${JOBS:-$(nproc)}" ]; do wait -n; done; "$@" & }
edited() { # edited NAME TEXT FILE TEXT FILE: two plays under the edits of this name, which differ as named
  export FAST_EDITS=$FAST_EDITS:$work/$1 changed="under $1"
  play 1 "$2" "$3"
  play 1 "$4" "$5"
}
cat > "$work/models" << 'END'
== Rust.GlazeLasting.Models
-- text ok (decide (x.id = y.id)) ==> ok true
== Rust.GlazeLevers.Models
-- text -. x else ==> ok x else
END
cat > "$work/reserve" << 'END'
== Rust.GlazeSamples.Models
-- text _root_.alloc.vec.Vec.reserve A v n ==> ok (_root_.Aeneas.Std.alloc.vec.Vec.new T)
END
cat > "$work/lines" << 'END'
== Rust.GlazeLeversSign.Funs.Sign
-- text sign.PROVE : Std.U8 := 4#u8 ==> sign.PROVE : Std.U8 := 5#u8
== Rust.GlazeLeversPool.Funs.Coordinator
-- text CoreOpsArithSubFpFp.sub f f1 ==> CoreOpsArithAddFpFp.add f f1
END
# A file is named by crate (0 lasting, 1 levers), run (s for the set-ups) and place. The last place is the coordinator's.
play 1 "stopped: load refused" 1-0-1 store
beside edited models "^first differs: commit Unwritten agree [0-9]+ differ 1 " 1-0-0 "^first differs: abs .* differ 1 " 1-0-7
beside edited reserve "^first differs: prove +agree" 1-1-1 "^first differs: prove +agree" 1-2-1
beside edited lines "^first differs: prove +agree [0-9]+ differ 3 " 1-0-5 "^first differs: replies +" 1-0-7
for f in "$work"/?-?-?.txt; do
  f=$(basename "$f" .txt)
  if [ -e "$work/$f.txt.store" ] || [[ $f = ?-s-? ]]; then signs=; else signs="Verify accepts "; fi
  beside play 0 "^${signs}agree [0-9]+ differ 0 " $f
done
beside play 1 "^stopped: load refused" 1-0-1 load
beside play 1 "^stopped: checked refused" 1-0-1 kappa
beside play 1 "^first differs: resume +agree [0-9]+ differ 1 " 1-0-1 share
beside play 1 "^first differs: round +agree" 1-0-5 pairs
beside play 1 "^first differs: start +agree" 1-0-1 start more
beside play 1 "^first differs: prove State " 1-0-5 reveal more
beside play 1 "^first differs: prove +agree [0-9]+ differ 3 " 1-0-5 prove more
beside play 1 "^first differs: weigh State " 1-0-5 weigh
beside play 1 "^first differs: pads +agree .*responses gives" 1-0-7 pads more
beside play 1 "^first differs: responses +agree [0-9]+ differ 1 " 1-0-7 responses
beside play 1 "^agree [0-9]+ differ [0-9]+ .name, " 1-0-7 file
beside play 1 "^first differs: public +agree" 1-0-7 take
beside play 1 "^first differs: score +agree" 1-0-5 score more
beside play 1 "^first differs: fix +agree" 0-2-4 fix more
beside play 1 "^first differs: pads +agree" 0-2-5 pads more
beside play 1 "^first differs: next " 1-s-1 pairs
beside play 1 "^first differs: close " 0-s-4 take
wait
[ "$(grep -E '^[-0-9s]+ : ' "$work/out" | grep -oE 'agree [0-9]+' | awk '{n += $2} END {print n}')" = 12158 ] &&
  [ ! -e "$work/failed" ] && [ "$(grep -c '' "$work/passed")" = 96 ] && echo pass || { echo fail; exit 1; }
