#!/bin/bash
# stateless-run.sh [fast]: plays the vector file of the crate nunatak-stateless on its translation, from the seeds to signatures
# that FIPS 204's Verify in Lean accepts. The values of key generation are left out.
# The program is StatelessRun.lean, made by recompile/build.sh, or with the word fast by fast/run.py.
# Their headers name the settings. The tests' seeds and digests take SHAKE256 from RimeKem.lean. Without the word fast, the trusted forms,
# opaque constants, twins and stubs of the program must be those of stateless-trusted.txt. Then come the controls, each of which
# must end as named: all values of the file changed, a bit of the seeds of one purpose changed, another message approved, one bit of the messages of a
# round changed on their way, and each change of stateless-plants.tsv (name, module, text, new text, end, with tabs). CODE names
# the folder code if it lies elsewhere, and JOBS the count of jobs. Exit 0 is a pass.
set -uo pipefail
[ "${1:-fast}" = fast ] || { echo "the argument is fast or none"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
vectors=$(cd "${CODE:-$here/../../../code}/nunatak-stateless/vectors" && pwd)
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
make() { # make NAME [MODULE OLD NEW]: the program $work/NAME/run, with one text changed
  mkdir "$work/$1"
  if [ "$route" = fast ]; then
    [ $# = 1 ] || printf '== %s\n-- text %s ==> %s\n' "${@:2}" > "$work/$1/edits"
    printf '#!/bin/bash\nFAST_EDITS=%q exec python3 %q StatelessRun "$@"\n' "${2:+$work/$1/edits}" "$here/fast/run.py" > "$work/$1/run"
    chmod +x "$work/$1/run"
  else
    bash "$here/recompile/build.sh" StatelessRun "$work/$1" "${@:2}" > "$work/$1/log" 2>&1 || { tail "$work/$1/log"; return 1; }
  fi
}
play() { # play PROGRAM EXIT END PART [CONTROL]: the run must exit so, and its signatures, first refusals and last line must match END
  local s=0 out
  out=$(timeout 3000 "$work/$1/run" "$4" "${from:-$vectors}/nunatak-stateless.txt" "${@:5}" 2> /dev/null < /dev/null) || s=$?
  out="signatures $(grep -c '^Verify accepts' <<< "$out"), $(grep -m1 '^Refusals' <<< "$out"), $(tail -n 1 <<< "$out")"
  [ $s = "$2" ] && grep -qE -- "$3" <<< "$out" && echo -n "as named, " || echo -n "WRONG, "
  echo "$1 ${*:4}${from:+ changed}: $out"
}
plant() {
  local name module old new end
  IFS=$'\t' read -r name module old new end <<< "$1"
  JOBS=2 make "$name" "$module" "$old" "$new" || { echo "WRONG, $name: not built"; return; }
  JOBS=2 play "$name" 1 "$end" sign
}
later() { # later COMMAND: runs it when a job is free
  while [ "$(jobs -r | grep -c '')" -ge "$jobs" ]; do wait -n; done
  count=$((count + 1))
  "$@" > "$work/out-$(printf %02d $count)" &
}
route=${1:-} jobs=${JOBS:-$(nproc)} count=0
ulimit -s unlimited
export LEAN_STACK_SIZE_KB=2000000
make plain || { echo fail; exit 1; }
if [ "$route" = fast ]; then
  "$work/plain/run"
else
  export LEAN_PATH=${LEAN_PATH:-$(cd "$here/.." && lake env printenv LEAN_PATH)}
  (cd "$work/plain" && grep '' trusted.txt opaque.txt twins.txt stubs.txt) | diff - "$here/stateless-trusted.txt" || { echo fail; exit 1; }
fi
a=$(grep -vcE '^(#|key generation)' "$vectors/nunatak-stateless.txt")
later play plain 0 "^signatures 2, Refusals .., agree $a differ 0 " again
mkdir "$work/changed"
sed -E '/^#/!{s/0$/x/; s/[^x]$/0/; s/x$/1/}' "$vectors/nunatak-stateless.txt" > "$work/changed/nunatak-stateless.txt"
from=$work/changed later play plain 1 "agree 0 differ $a " sign
while IFS=: read -r control end; do later play plain 1 "$end" sign $control; done <<'END'
seed key:signatures 1, .* agree 2 differ 4 .pk,
seed piece:agree 4 differ 2 .nonce 0
approved:signatures 0, Refusals .Unapproved., stopped: no signature
seed stamps:signatures 1, Refusals .., agree 5 differ 1 .transcript
hop 0 0 5:signatures 1, Refusals .., agree 5 differ 1 .transcript
hop 0 0 42:signatures 1, Refusals .Malformed., agree 5 differ 1 .transcript
hop 0 0 72:signatures 1, Refusals .Order., agree 5 differ 1 .transcript
hop 0 1 100:signatures 1, Refusals .Link., agree 5 differ 1 .transcript
hop 2 0 332:signatures 1, Refusals .Link., agree 5 differ 1 .transcript
hop 3 1 200:signatures 1, Refusals .Link., agree 5 differ 1 .transcript
END
while IFS= read -r line; do later plant "$line"; done < "$here/stateless-plants.tsv"
wait
cat "$work"/out-*
if [ "$(cat "$work"/out-* | grep -c '^as named, ')" = $count ] && [ $count = 25 ]; then echo "pass, by ${route:-recompile}"; else echo fail; exit 1; fi
