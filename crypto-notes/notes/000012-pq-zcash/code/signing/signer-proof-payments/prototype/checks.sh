#!/bin/sh
# checks.sh DIR: with Lean, exports the parts again, compares them with the stored ones, and runs the mechanical check
# on the files that circuits.sh wrote in DIR. Then it checks the link and the merger with one rule left out.
# Last, Lean's validator judges a chain and the pool's forms. It needs about 20 GB of memory.
set -e
here=$(cd "$(dirname "$0")" && pwd); lean=$here/../../../../lean; dir=$(cd "$1" && pwd); new=$(mktemp -d)
run() { f=$1; shift; python3 "$lean/build.py" --exe signing/signer-proof-payments/tools/$f.lean "$@"; }
run ExportParts "$new" > /dev/null
for f in "$new"/*; do cmp "$f" "$dir/parts/$(basename "$f")"; done
echo "the stored parts are Lean's"
run Check "$dir"
for rule in 27 columns; do
  echo "without rule $rule:"; "$here/target/release/lay" "$dir/parts" "$dir/weak" $rule; run Check "$dir/weak" 11 12
done
"$here/target/release/chain" "$dir" "python3 $lean/build.py --exe signing/signer-proof-payments/tools/Node.lean"
