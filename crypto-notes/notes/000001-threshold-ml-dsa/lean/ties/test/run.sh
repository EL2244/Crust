#!/bin/bash
# run.sh COUNT: runs the crates model-test and chain-model-test in Rust and their translations in Lean on the same seeded inputs, and compares
# each result. Then it changes one model at a time, as controls.txt lists (case, text, new text, with tabs), and each
# change must make its case differ. It also fails if a translation calls a model of Rust/Std that no case names, or if
# under a tenth of a case's inputs give a value, or if a model of a library call that a crate keeps has no case or differs from Rust
# (kept.py says which models it leaves out). CODE names the folder code if it lies elsewhere, and JOBS the count of controls at once. It needs cargo, rsync, python3, and
# lake with the project laid as README.md says. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ties=$(dirname "$here")
code=${CODE:-$(cd "$ties/../../code" && pwd)}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "$code" && cargo run -q --release --locked -p model-test -- "${1:-200}") > "$work/lines.txt"
(cd "$code/../commonware" && cargo run -q --release --locked -p chain-model-test -- "${1:-200}") >> "$work/lines.txt"
play() { # play TIES LINES: builds the translation in TIES and compares it on LINES, into LINES.out. 0 if no line differs.
  (cd "$1" && lake build -q Rust.ModelTest.Funs Rust.ChainModelTest.Funs > "$2.out" 2>&1) || { tail -20 "$2.out"; return 2; }
  (cd "$1" && lake env lean --run "$here/Run.lean" "$2") > "$2.out" || true
  tail -n 1 "$2.out" | grep -q "^cases .* lines $(grep -c '' "$2") differ" || { echo "the comparison did not end"; return 2; }
  tail -n 1 "$2.out" | grep -q ' differ 0$'
}
verdict=pass
play "$ties" "$work/lines.txt" || { [ $? = 1 ] || exit 2; verdict=fail; }
cat "$work/lines.txt.out"
few=$(awk '$2 == "agree" && ($3 - $7) * 10 < $3 + $5 {print $1}' "$work/lines.txt.out")
[ -z "$few" ] || { echo "too few values:" $few; verdict=fail; }
n=0
copy=$(dirname "$ties")/.ties-control-$$ # beside ties, since the project names its packages by relative paths
trap 'rm -rf "$work" "$copy" "$copy"-*' EXIT
fresh() { # fresh COPY: the project files, and the three folders that the translations import
  (cd "$ties" && shopt -s nullglob &&
    rsync -aR --delete lake* lean-toolchain .lake/package-* {,.lake/build/lib/lean/,.lake/build/ir/}Rust/{Std,ModelTest,ChainModelTest} "$1/")
}
python3 "$here/kept.py" "$ties/Rust" > "$work/kept.txt"
while read -r kind file name; do
  [ "$kind" != lacking ] || { echo "model with no case, or that could hide a twin or a helper: $name in $file"; verdict=fail; }
  [ "$kind" = play ] || continue
  fresh "$copy"
  python3 "$here/kept.py" "$ties/Rust" "$file" "$name" "$copy/Rust"
  if play "$copy" "$work/lines.txt" < /dev/null; then echo "kept model: $name in $file agrees"; else echo "kept model: $name in $file differs or did not run"; verdict=fail; fi
done < "$work/kept.txt"
echo "kept models:" $(cut -d' ' -f1 "$work/kept.txt" | sort | uniq -c)
control() { # control NUMBER CASE OLD NEW
  local after
  fresh "$copy-$1"
  python3 - "$copy-$1/Rust/Std" "$3" "$4" <<'END'
import glob, sys
folder, old, new = sys.argv[1:]
files = [folder + "/Models.lean", folder + "/Defaults.lean", folder + "/../ModelTest/Models.lean"] + glob.glob(glob.escape(folder) + "/Extra/*.lean")
files = [p for p in files if old in open(p, encoding="utf-8").read()]
assert len(files) == 1 and open(files[0], encoding="utf-8").read().count(old) == 1, "a control's text must stand once in the models: " + old
text = open(files[0], encoding="utf-8").read()
open(files[0], "w", encoding="utf-8").write(text.replace(old, new))
END
  awk -v c="$2" '$3 == c' "$work/lines.txt" > "$work/part-$1"
  play "$copy-$1" "$work/part-$1" || [ $? = 1 ] || { echo "control $1: $2 did not run"; return; }
  after=$(awk -v c="$2" '$1 == c {print $5}' "$work/part-$1.out")
  if [ "${after:-0}" -gt 0 ]; then echo "control $1: $2 differs on $after lines"; else echo "control $1: $2 was not seen to differ"; fi
  rm -rf "$copy-$1" "$work/part-$1"{,.out}
}
while IFS=$'\t' read -r name old new; do
  n=$((n + 1))
  while [ "$(jobs -r | grep -c '')" -ge "${JOBS:-4}" ]; do wait -n || true; done
  LEAN_NUM_THREADS=2 control $n "$name" "$old" "$new" > "$work/control-$(printf %04d $n)" 2>&1 < /dev/null &
done < "$here/controls.txt"
wait
cat "$work"/control-*
[ "$(cat "$work"/control-* | grep -c '^control [0-9]*: .* differs on ')" = "$n" ] || verdict=fail
[ "$n" -gt 0 ] && [ "$n" = "$(grep -c '' "$here/controls.txt")" ] || { echo "controls: $n read, not the count of controls.txt"; verdict=fail; }
echo "$verdict"
[ "$verdict" = pass ]
