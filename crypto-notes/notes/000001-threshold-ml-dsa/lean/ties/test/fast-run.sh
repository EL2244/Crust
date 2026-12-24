#!/bin/bash
# fast-run.sh COUNT: compares the fast copy that fast/run.py builds with Rust. It plays Run.lean on that copy, on the cases of the crates
# model-test and chain-model-test that run.sh plays on the checked library, and no result may differ. Then it changes one text of the fast
# forms at a time, in each of the 11 that stand for our models and at two places for the library's (the text on xor stands
# in the signed and the unsigned form), and each such run must differ. CODE names the folder code if it lies elsewhere, and JOBS
# the count of jobs. It needs cargo and what fast/run.py needs. Exit 0 is a pass.
set -euo pipefail
unset FAST_EDITS FAST_FIRST FAST_UNDER
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "$code" && cargo run -q --release --locked -p model-test -- "${1:-200}") > "$work/lines"
(cd "$code/../commonware" && cargo run -q --release --locked -p chain-model-test -- "${1:-200}") >> "$work/lines"
lines=$(grep -c '' "$work/lines") jobs=${JOBS:-$(nproc)} count=0
play() { # play NAME COUNT: the run must compare all lines, and the count of those that differ must match
  local out
  out=$(python3 "$here/fast/run.py" Run "$work/lines" 2>&1 | tail -n 1) || true
  grep -qxE "cases [0-9]+ lines $lines differ $2" <<< "$out" && echo -n "as named, " || echo -n "WRONG, "
  echo "$1: $out"
}
play unchanged 0 > "$work/out-00"
while IFS=$'\t' read -r module old new; do
  count=$((count + 1))
  printf '== %s\n-- text %s ==> %s\n' "$module" "$old" "$new" > "$work/edits-$count"
  while [ "$(jobs -r | grep -c '')" -ge $(((jobs + 3) / 4)) ]; do wait -n; done
  FAST_EDITS=$work/edits-$count JOBS=$((jobs < 4 ? jobs : 4)) play "$new" '[1-9][0-9]*' > "$work/out-$(printf %02d $count)" < /dev/null &
done <<'END'
Aeneas.Std.Scalar.Bitwise	Fast.xor ty.numBits	Fast.or ty.numBits
Aeneas.Std.Slice	.ok (s.view 0 r.end.val)	.ok (s.view 0 (r.end.val - 1))
Rust.Std.Models	.ok (v.slice.leng = 0)	.ok (v.slice.leng = 1)
Rust.Std.Models	v.slice.at (v.slice.leng - 1)	v.slice.at 0
Rust.Std.Models	.ok s[0]?	.ok s[1]?
Rust.Std.Models	.ok s[s.leng - 1]?	.ok s[s.leng - 2]?
Rust.Std.Models	(min n (s.leng - a))	(min (n - 1) (s.leng - a))
Rust.Std.Models	Fast.part s.arr (s.off + a)	Fast.part s.arr s.off
Rust.Std.Models	if n.val < v.slice.leng	if n.val + 1 < v.slice.leng
Rust.Std.Models	fun m => .ok ⟨m⟩	fun _ => .ok a
Rust.Std.Models	fun m => .ok (.ofArr m)	fun _ => .ok s
Rust.Std.Models	.ok (alloc.vec.Vec.new Z)	.ok v
Rust.Std.Models	Fast.sub 32 0 x.bv.toNat	Fast.sub 32 1 x.bv.toNat
END
wait
cat "$work"/out-*
forms=$(awk '/^== / {ours = $2 ~ /^Rust[.]/} ours && /^-- (fast|special|whole) /' "$here/fast/edits.txt" | grep -c '')
[ "$forms" = 11 ] || echo "edits.txt holds $forms forms for our models, and the controls are for 11"
if [ "$forms" = 11 ] && [ $count = 13 ] && [ "$(cat "$work"/out-* | grep -c '^as named, ')" = 14 ]; then echo pass; else echo fail; exit 1; fi
