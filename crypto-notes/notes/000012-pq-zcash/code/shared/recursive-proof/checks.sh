#!/bin/sh
# checks.sh VARIANT DIR: with Lean, exports the parts of the circuits again, compares them with the stored ones,
# and runs recAll and svOk on the files that circuits.sh wrote in DIR. It needs about 20 GB of memory.
set -e
lean=$(cd "$(dirname "$0")/../../../lean" && pwd); dir=$(cd "$2" && pwd); new=$(mktemp -d)
[ "$(cat "$dir/variant")" = "$1" ] || { echo "$2 holds another variant" >&2; exit 1; }
case $1 in
  seeded) tools=systems/recursive-machine-checks/tools;;
  *) tools=short-proofs/self-verifying-proof-coding/$1/run;;
esac
[ ! -f "$dir/setting" ] || cp "$dir/setting" "$new"
python3 "$lean/build.py" --exe $tools/ExportParts.lean "$new" > /dev/null
for f in "$new"/p.* "$new"/tag1032; do cmp "$f" "$dir/$(basename "$f")"; done
echo "$1: the stored parts are Lean's"
python3 "$lean/build.py" --exe $tools/Check.lean "$dir" > "$new/check" || { cat "$new/check"; exit 1; }
tail -n 2 "$new/check"; rm -r "$new"
