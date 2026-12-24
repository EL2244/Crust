#!/bin/sh
# checks.sh DIR: with Lean, exports the parts again, compares them with the stored ones, and checks the circuit files in DIR.
# After controls.sh, it also checks the circuits from which a check was removed.
here=$(cd "$(dirname "$0")" && pwd); dir=$(cd "$1" && pwd); new=$(mktemp -d) || exit
[ -f "$dir/debts/sizes" ] || { echo "run circuits.sh first" >&2; exit 1; }
tool() { t=$1; shift; python3 "$here/../../../../lean/build.py" --exe keys/deferred-authorization-debts/tools/$t.lean "$@"; }
cut=$(ls -d "$dir"/debts/without-* | sed 's/.*-//' | sort -n)
for v in debts alone; do mkdir "$new/$v"; cp "$dir/$v/sizes" "$new/$v" || exit 1; tool ExportDebts "$new/$v" $v || exit 1; done
tool ExportDebts "$new/debts" debts $cut || exit 1
(cd "$new" && find . -name 'p.*' | while read f; do cmp "$f" "$dir/$f" || exit 1; done) && echo "the stored parts are Lean's"
for v in debts alone; do echo $v; tool CheckDebts "$dir/$v" $v; done
for k in $cut; do
  d="$dir/debts/without-$k"
  [ ! -f "$d/lines" ] || echo "without check $k, $(tool CheckDebts "$d" debts $(cd "$d" && find . -name 'c.*' -type f | cut -c5-) | tail -1)"
done
