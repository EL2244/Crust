#!/bin/bash
# aggregate-packed.sh DIR: evaluates the premise Unpacks of Refine.Aggregate on the twelve systems of the crate aggregate-verify,
# with the plain lists B.trw in DIR (those of run/aggregate-lists.sh), and then on changed files, which must fail.
# The modules of the test import no library, so they are compiled alone. CODE names the folder code if it lies elsewhere.
# It needs lean and leanc. Exit 0 is a pass.
set -euo pipefail
dir=$(realpath "$1")
here=$(cd "$(dirname "$0")" && pwd)
ties=$(dirname "$here")
crate=$(cd "${CODE:-$ties/../../code}/aggregate/verify" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH=$work
c=()
build() { # build MODULE: its imports first
  local path=${1//.//} root=$ties
  [ -f "$work/$path.olean" ] && return
  [ -f "$root/$path.lean" ] || root=$(dirname "$ties")
  for m in $(sed -n 's/^import //p' "$root/$path.lean"); do build "$m"; done
  mkdir -p "$work/$(dirname "$path")"
  (cd "$root" && lean -o "$work/$path.olean" -c "$work/$path.c" "$path.lean")
  c+=("$work/$path.c")
}
build Refine.Aggregate.Statement.Packed.Test
(cd "$here" && lean -c "$work/main.c" AggregatePacked.lean)
leanc -O2 -DNDEBUG -o "$work/packed" "$work/main.c" "${c[@]}"
# One line for each pin: its system byte, and the prefix and packed list in its row of the table of files.
python3 - "$crate/src/pins" > "$work/pins" <<'END'
import re, sys
files = open(sys.argv[1] + "/files.rs").read()
path = dict(re.findall(r'const (\w+): &\[u8\] =\s*include_bytes!\("([^"\s]+)"\)', files))
rows = re.findall(r"\[(\w+),\s*(\w+),\s*(\w+),?\s*\]", files[files.index("static FILES"):])
for system, row in re.findall(r"(?s)class: (\d+),.*?files: (\d+),", open(sys.argv[1] + "/two_layer.rs").read()):
    print(system, *(sys.argv[1] + "/" + path[x] for x in rows[int(row)][:2]))
END
ulimit -s unlimited
ulimit -v 8000000
verdict=pass
run() { # run EXIT SYSTEM PREFIX PACKED PLAIN [FILE PLACE]
  local s=0
  "$work/packed" "${@:2}" || s=$?
  echo "system $2 ${*:6} exit $s"
  [ $s = "$1" ] || verdict=fail
}
[ "$(grep -c '' "$work/pins")" = 12 ] && ! grep -qvE '^[0-9]+ ' "$work/pins" || { echo "the table of pins was not read"; echo fail; exit 1; }
while read -r system prefix packed; do run 0 "$system" "$prefix" "$packed" "$dir/$((system / 4 * 4)).trw"; done < "$work/pins"
read -r system prefix packed < "$work/pins"
for place in 0 152 240; do run 1 "$system" "$prefix" "$packed" "$dir/$system.trw" 0 $place; done
run 1 "$system" "$prefix" "$packed" "$dir/$system.trw" 1 $(($(stat -c %s "$packed") - 9))
run 1 "$system" "$prefix" "$packed" "$dir/$system.trw" 2 $(($(stat -c %s "$dir/$system.trw") - 1))
run 1 "$system" "$prefix" "$packed" "$dir/$((system + 4)).trw"
echo $verdict
[ $verdict = pass ]
