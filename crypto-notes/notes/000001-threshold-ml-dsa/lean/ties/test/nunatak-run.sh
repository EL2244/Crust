#!/bin/bash
# nunatak-run.sh [fast]: plays the two vector files of the crate nunatak on its translation, from the seeds to signatures that
# FIPS 204's Verify in Lean accepts. The program is NunatakRun.lean, made by recompile/build.sh, or with the word fast by
# fast/run.py. Their headers name the settings. ML-KEM is written in RimeKem.lean, and the tests' seeds and digests take SHAKE256 from it. Without the word
# fast, the trusted forms, opaque constants, twins and stubs of the program must be those of nunatak-trusted.txt. Then come the controls, each of
# which must end as named: all values of a file changed, a bit of the seeds of one purpose or of the messages at one place changed, and each
# change of nunatak-plants.tsv (name, module, text, new text, part, end, with tabs). CODE names the folder code if it lies elsewhere, and
# JOBS the count of jobs. Exit 0 is a pass.
set -uo pipefail
[ "${1:-fast}" = fast ] || { echo "the argument is fast or none"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
vectors=$(cd "${CODE:-$here/../../../code}/nunatak/vectors" && pwd)
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
make() { # make NAME [MODULE OLD NEW]: the program $work/NAME/run, with one text changed
  mkdir "$work/$1"
  if [ "$route" = fast ]; then
    [ $# = 1 ] || printf '== %s\n-- text %s ==> %s\n' "${@:2}" > "$work/$1/edits"
    printf '#!/bin/bash\nFAST_EDITS=%q exec python3 %q NunatakRun "$@"\n' "${2:+$work/$1/edits}" "$here/fast/run.py" > "$work/$1/run"
    chmod +x "$work/$1/run"
  else
    bash "$here/recompile/build.sh" NunatakRun "$work/$1" "${@:2}" > "$work/$1/log" 2>&1 || { tail "$work/$1/log"; return 1; }
  fi
}
play() { # play PROGRAM EXIT END PART [CONTROL]: the run must exit so, and the count of signatures with its last line must match END
  local s=0 file=${from:-$vectors}/nunatak.txt out
  [[ $4 != key* ]] || file=${from:-$vectors}/keygen.txt
  out=$("$work/$1/run" "$4" "$file" "${@:5}" 2> /dev/null < /dev/null) || s=$?
  out="signatures $(grep -c '^Verify accepts' <<< "$out"), $(tail -n 1 <<< "$out")"
  [ $s = "$2" ] && grep -qE -- "$3" <<< "$out" && echo -n "as named, " || echo -n "WRONG, "
  echo "$1 ${*:4}${from:+ changed}: $out"
}
plant() {
  local name module old new part end
  IFS=$'\t' read -r name module old new part end <<< "$1"
  JOBS=2 make "$name" "$module" "$old" "$new" || { echo "WRONG, $name: not built"; return; }
  JOBS=2 play "$name" 1 "$end" "$part"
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
  (cd "$work/plain" && grep '' trusted.txt opaque.txt twins.txt stubs.txt) | diff - "$here/nunatak-trusted.txt" || { echo fail; exit 1; }
fi
a=$(grep -vc '^#' "$vectors/nunatak.txt") b=$(grep -vc '^#' "$vectors/keygen.txt")
n=$(sed -n 's/^messages signed .* = \(..\)000000$/\1/p' "$vectors/nunatak.txt")
[[ $n =~ ^[0-9a-f]{2}$ ]] || { echo "nunatak.txt gives no count of messages"; echo fail; exit 1; }
n=$((1 + 16#$n))
later play plain 0 "^signatures $n, agree $a differ 0 " sign
later play plain 0 "^signatures 1, agree $b differ 0 " keygen
mkdir "$work/changed"
for f in nunatak keygen; do sed -E '/^#/!{s/0$/x/; s/[^x]$/0/; s/x$/1/}' "$vectors/$f.txt" > "$work/changed/$f.txt"; done
from=$work/changed later play plain 1 "agree 0 differ $a " sign
from=$work/changed later play plain 1 "agree 0 differ $b " keys
while IFS=: read -r part control end; do later play plain 1 "$end" $part $control; done <<'END'
first:seed key:signatures 1, agree 1 differ 3 .pk,
first:seed split:signatures 1, .* differ [12] .transcript
first:seed n2:signatures 1, agree 2 differ 2 .transcript, signature
keys:seed keygen:agree 4 differ 5 .generation
keys:seed link:agree 0 differ 9 .generation transcript, generation pk
keys:hop 0 0 1 10:checked gives Order
keys:hop 0 1 1 30:checked gives Order
keys:hop 0 2 0 200:round 3 gives Mac
keys:hop 0 9 0 10:finish gives Mac
first:hop 1 0 0 0:join gives Order
first:hop 1 0 1 5:deal gives Mac
first:hop 1 1 1 100:dealt gives Mac
first:hop 1 5 0 100:exchange gives Mac
first:hop 2 0 0 200:cosign gives Mac
first:hop 2 1 1 20:signing gives Mac
END
while IFS= read -r line; do later plant "$line"; done < "$here/nunatak-plants.tsv"
wait
cat "$work"/out-*
if [ "$(cat "$work"/out-* | grep -c '^as named, ')" = $count ] && [ $count = 33 ]; then echo "pass, by ${route:-recompile}"; else echo fail; exit 1; fi
