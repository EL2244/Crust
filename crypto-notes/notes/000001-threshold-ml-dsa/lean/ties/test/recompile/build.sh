#!/bin/bash
# build.sh TOP OUT [MODULE OLD NEW]: makes the program OUT/run from the module TOP, which defines main (see README.md).
# Modules that lie in the folders of FIRST (split by colons), in this folder or in test are built here, unless LEAN_PATH holds
# TOP already. The others are the checked objects on LEAN_PATH, which lake builds and names if the variable is not set.
# As a control, the text OLD, which must stand once in MODULE (or in replay.h or replay.c), is first replaced by NEW. JOBS sets
# the count of jobs, and AENEAS names the folder of Aeneas's library.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
ties=$(cd "$here/../.." && pwd)
top=$1 changed=${3:-} old=${4:-} new=${5:-}
rm -rf "${2:?}/lib" "${2:?}/src"
mkdir -p "$2/lib" "$2/src"
out=$(realpath "$2")
change() { # change FILE
  python3 -c 'import sys; f, a, b = sys.argv[1:]; t = open(f, encoding="utf-8").read()
assert t.count(a) == 1, "the text must stand once"; open(f, "w", encoding="utf-8").write(t.replace(a, b))' "$1" "$old" "$new"
}
cp "$here"/{link.py,replay.h,replay.c} "$out/src"
if [[ $changed == replay.? ]]; then change "$out/src/$changed"; changed=; fi
find_in() { # find_in FOLDERS FILE: the first folder that holds the file
  local IFS=: f
  for f in $1; do [ ! -e "$f/$2" ] || { echo "$f"; return; }; done
  return 1
}
sources=${FIRST:+$FIRST:}$here:$ties/test
own=() others=() seen=" "
walk() { # walk MODULE: its imports first
  local m f
  [[ $seen != *" $1 "* ]] || return 0
  seen+="$1 "
  if f=$(find_in "$sources" "${1//.//}.lean"); then
    for m in $(sed -n 's/^import //p' "$f/${1//.//}.lean"); do walk "$m"; done
    own+=("$1")
  elif [[ $1 != Lean* ]]; then others+=("+$1"); fi
}
if [ -z "${LEAN_PATH:-}" ] || ! find_in "$LEAN_PATH" "${top//.//}.olean" > /dev/null; then walk Replay.Boxes; walk "$top"; fi
if [ -z "${LEAN_PATH:-}" ]; then
  (cd "$ties" && lake build -q "${others[@]}")
  LEAN_PATH=$(cd "$ties" && lake env printenv LEAN_PATH)
fi
if [ -n "$changed" ] && [[ " ${own[*]} " != *" $changed "* ]]; then # Lean looks a module up by its first name
  cp -rs "$(realpath "$(find_in "$LEAN_PATH" "${changed//.//}.olean")")/${changed%%.*}" "$out/lib"
  rm "$out/lib/${changed//.//}".*
  own=("$changed" "${own[@]}")
fi
PATH=$(cd "$ties" && lean --print-prefix)/bin:$PATH # the project's toolchain, in any folder
export LEAN_PATH=$out/lib:$LEAN_PATH
filled() { python3 "$here/cut.py" "$(lean --print-prefix)/src/lean" "${AENEAS:-$ties/../../../../tools/aeneas/library}" "$1"; }
for m in "${own[@]}"; do
  path=${m//.//}
  mkdir -p "$(dirname "$out/src/$path")" "$(dirname "$out/lib/$path")"
  filled "$(find_in "$sources:$ties:$ties/.." "$path.lean")/$path.lean" > "$out/src/$path.lean"
  [ "$m" != "$changed" ] || change "$out/src/$path.lean"
  (cd "$out/src" && lean -Dlinter.all=false -o "$out/lib/$path.olean" "$path.lean")
done
tool=$ties/.lake/recompile-$({ cat "$here"/{Recompile.lean,build.sh,cut.py,cut.sha256}; command -v lean; } | sha256sum | cut -c1-16)
if [ ! -x "$tool" ]; then
  filled "$here/Recompile.lean" > "$out/Recompile.lean"
  (cd "$out" && lean -c recompile.c Recompile.lean)
  leanc -O2 -DNDEBUG -rdynamic -o "$out/recompile" "$out/recompile.c"
  mkdir -p "$ties/.lake"
  cp "$out/recompile" "$tool.$$"
  mv "$tool.$$" "$tool"
fi
LEAN_STACK_SIZE_KB=8000000 "$tool" "$top" "$out"
lean --run "$here/Twins.lean" "$top" "$out"
python3 "$out/src/link.py" "$out" "$out/run" "${JOBS:-$(nproc)}"
