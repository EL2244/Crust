#!/bin/bash
# aggregate-run.sh [fast | register]: runs the translation of the crate aggregate-verify on the shared cases of the two-layer form. The
# program is AggregateRun.lean, made by recompile/build.sh, or with the word fast by fast/run.py. Their headers name the settings.
# Each of the 172 cases must give the verdict that it names. SHA-512 and the crate's files are outside calls. So the digest is
# compared with sha512sum, and each term list with its pinned SHA-256 digest, which the crate tests outside the translation. With
# no word, the trusted forms, opaque constants, twins and stubs of the program must be those of aggregate-trusted.txt. Then come the controls,
# under which a case must give another verdict: one bit changed in a file, past the pin, and each change of aggregate-plants.tsv
# (name, module, text, new text, system byte, case, verdict, with tabs). CODE names the folder code if it lies elsewhere, and JOBS
# the count of jobs. It needs Python 3.10. Exit 0 is a pass.
# With the word register, the program is AggregateRegister.lean, made by recompile/build.sh, and the same four kinds must be those of
# aggregate-register-trusted.txt. It registers the keys of the
# stored list named 256, which must give the stored header and identifier, and runs the cases on that list under the result.
# It also runs the eight short lists that Register refuses. The controls are one bit changed in a key and the changes of
# aggregate-register-plants.tsv (name, module, text, new text, list, verdict). Each whole registration takes about
# half an hour on one core.
set -uo pipefail
[[ ${1:-fast} =~ ^(fast|register)$ ]] || { echo "the argument is fast, register or none"; exit 2; }
here=$(cd "$(dirname "$0")" && pwd)
code=$(cd "${CODE:-$here/../../../code}" && pwd)
data=$code/aggregate/vectors/data/two-layer
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
python3 - "$code/aggregate/verify/src/pins" "$data/cases.json" > "$work/files" <<'END' || { echo fail; exit 1; }
import hashlib, json, re, sys
assert [len(json.load(open(sys.argv[2]))[k]) for k in ("cases", "list_cases")] == [127, 45]
files = open(sys.argv[1] + "/files.rs").read()
path = dict(re.findall(r'const (\w+): &\[u8\] =\s*include_bytes!\("([^"\s]+)"\)', files))
rows = re.findall(r"\[(\w+),\s*(\w+),\s*(\w+),?\s*\]", files[files.index("static FILES"):])
for row, pin in zip(rows, re.findall(r'b"([0-9a-f]{64})"', open(sys.argv[1] + "/digests.rs").read()), strict=True):
    row = [sys.argv[1] + "/" + path[x] for x in row]
    assert hashlib.sha256(open(row[1], "rb").read()).hexdigest() == pin, row[1]
    print(*row)
END
make() { # make NAME [MODULE OLD NEW]: the program $work/NAME/run, with one text changed
  mkdir "$work/$1"
  if [ "$route" = fast ]; then
    [ $# = 1 ] || printf '== %s\n-- text %s ==> %s\n' "${@:2}" > "$work/$1/edits"
    printf '#!/bin/bash\nFAST_EDITS=%q exec python3 %q AggregateRun "$@"\n' "${2:+$work/$1/edits}" "$here/fast/run.py" > "$work/$1/run"
    chmod +x "$work/$1/run"
  else
    bash "$here/recompile/build.sh" "$top" "$work/$1" "${@:2}" > "$work/$1/log" 2>&1 || { tail "$work/$1/log"; return 1; }
  fi
}
room() { while [ "$(jobs -r | grep -c '')" -ge "$jobs" ]; do wait -n; done; }
route=${1:-} jobs=${JOBS:-$(nproc)} bad=0 top=AggregateRun trusted=aggregate-trusted.txt
[ "$route" != register ] || top=AggregateRegister trusted=aggregate-register-trusted.txt
ulimit -s unlimited
export LEAN_STACK_SIZE_KB=2000000
make plain || { echo fail; exit 1; }
if [ "$route" != fast ]; then
  export LEAN_PATH=${LEAN_PATH:-$(cd "$here/.." && lake env printenv LEAN_PATH)}
  (cd "$work/plain" && grep '' trusted.txt opaque.txt twins.txt stubs.txt) | diff - "$here/$trusted" || bad=1
fi
run() { "$work/plain/run" "$@"; }
seen() { # seen NAME VERDICT: reads the output of a control
  local got
  got=$(head -n 1 | cut -f1,3)
  case $got in "fail	$2"*) echo "control $1: $2" ;; *) echo "control $1: not seen, $got" ;; esac
}
if [ "$route" = register ]; then
  plant() {
    local name module old new list verdict
    IFS=$'\t' read -r name module old new list verdict <<< "$1"
    JOBS=2 make "$name" "$module" "$old" "$new" || { echo "control $name: not built"; return; }
    "$work/$name/run" "$data" "$work/files" "$list" | grep -m 1 '^fail' | seen "$name" "$verdict"
  }
  { run "$data" "$work/files" refusals; run "$data" "$work/files" 256; } > "$work/cases" &
  run "$data" "$work/files" 256 1000 | seen "key byte" other > "$work/control-key" &
  while IFS= read -r line; do room; plant "$line" > "$work/control-${line%%$'\t'*}" < /dev/null & done < "$here/aggregate-register-plants.tsv"
  wait
  cat "$work/cases" "$work"/control-*
  grep -qx 'cases 8 wrong 0' "$work/cases" && grep -qx 'cases 44 wrong 0' "$work/cases" || bad=1
  [ "$(cat "$work"/control-* | grep '^control ' | grep -vc ': not ')" = 4 ] && [ "$(ls "$work"/control-* | wc -l)" = 4 ] || bad=1
  if [ $bad = 0 ]; then echo "pass, register"; exit 0; else echo fail; exit 1; fi
fi
for n in 0 1 111 112 127 128 239 240 59418; do
  head -c $n "$data/aggregate-16.dat" > "$work/part"
  [ "$(run sha512 "$work/part")" = "$(sha512sum < "$work/part" | cut -c1-128)" ] || { echo "SHA-512 differs on $n bytes"; bad=1; }
done
run "$data" "$work/files" > "$work/cases" &
run "$data" "$work/files" 16 "vector 16" > "$work/unchanged" &
spoil() { # spoil COLUMN PLACE: one bit of a file of system 16
  local row
  read -r -a row < "$work/files"
  python3 -c 'import sys; b = bytearray(open(sys.argv[1], "rb").read()); b[int(sys.argv[2])] ^= 1; sys.stdout.buffer.write(b)' \
    "${row[$1]}" "$2" > "$work/file-$1-$2"
  [ "$(cmp -l "${row[$1]}" "$work/file-$1-$2" 2>&1 | grep -c '')" = 1 ] && [ -s "$work/file-$1-$2" ] || { echo "control file $1: not applied"; return; }
  row[$1]=$work/file-$1-$2
  { echo "${row[*]}"; tail -n +2 "$work/files"; } > "$work/files-$1-$2"
  run "$data" "$work/files-$1-$2" 16 "vector 16" | seen "file $1, byte $2" Unsupported
}
plant() {
  local name module old new system case verdict
  IFS=$'\t' read -r name module old new system case verdict <<< "$1"
  JOBS=2 make "$name" "$module" "$old" "$new" || { echo "control $name: not built"; return; }
  JOBS=2 "$work/$name/run" "$data" "$work/files" "$system" "$case" | seen "$name" "$verdict"
}
for place in "0 200" "1 40000" "1 -1" "2 100"; do room; spoil $place > "$work/control-${place// /-}" & done
while IFS= read -r line; do room; plant "$line" > "$work/control-${line%%$'\t'*}" < /dev/null & done < "$here/aggregate-plants.tsv"
wait
cat "$work/cases" "$work/unchanged" "$work"/control-*
grep -qx 'cases 172 wrong 0' "$work/cases" && grep -qx 'cases 1 wrong 0' "$work/unchanged" || bad=1
[ "$(cat "$work"/control-* | grep '^control ' | grep -vc ': not ')" = 22 ] && [ "$(ls "$work"/control-* | wc -l)" = 22 ] || bad=1
if [ $bad = 0 ]; then echo "pass, by ${route:-recompile}"; else echo fail; exit 1; fi
