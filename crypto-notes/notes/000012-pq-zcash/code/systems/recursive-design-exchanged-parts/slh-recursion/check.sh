#!/bin/sh
# check.sh DIR: with Lean, exports the parts again, compares them with the stored ones, and runs the mechanical check on the
# files that `run.sh seeded DIR` wrote. It needs about 13 GB of memory.
set -e
lean=$(cd "$(dirname "$0")/../../../../lean" && pwd); dir=$(cd "$1" && pwd); new=$(mktemp -d)
tools=systems/recursive-design-exchanged-parts/slh-dsa/run
python3 "$lean/build.py" --exe $tools/SlhExport.lean "$new"
for f in "$new"/p.*; do cmp "$f" "$dir/$(basename "$f")"; done
echo "the stored parts are Lean's"
python3 "$lean/build.py" --exe $tools/SlhCheck.lean "$dir"
