#!/bin/bash
# aggregate-lists.sh [DIR]: runs the tests that the theorems on the circuits take on the term lists and placements in DIR
# (see AggregateLists.lean), with planted faults. With no DIR it takes the files that
# `cargo run --release -p aggregate --example dump-lists DIR` writes in ../code; aggregate-lists.last holds their sums. The modules that record the circuits import
# no library, so they are compiled to native code first. The script prints pass and exits with 0 if all tests pass and each
# fault is refused.
set -uo pipefail
work=$(mktemp -d) || exit 2
trap 'rm -rf "$work"' EXIT
dir=$(realpath "${1:-$work}") || exit 2
cd "$(dirname "$0")/.." || exit 2
[ $# -gt 0 ] || (cd ../code && cargo run -q --release -p aggregate --example dump-lists "$work") || exit 2
(cd "$dir" && grep -v '^#' "$OLDPWD/run/aggregate-lists.last" | sha256sum -c --quiet) || echo "these files do not have the sums of aggregate-lists.last"
lake build $(awk '/^import/ {print "+" $2}' run/AggregateLists.lean) > "$work/build.log" 2>&1 || { tail "$work/build.log"; exit 2; }
python3 - > "$work/native" <<'END'
import re, os
seen = {}
home = lambda m: '../../000014-standards/lean/' if m.split('.')[0] in ('Standards', 'Forms') else ''
def plain(m):  # the module and all that it imports lie in this development or in note 000014
    if m not in seen:
        f = home(m) + m.replace('.', '/') + '.lean'
        seen[m] = os.path.exists(f) and all([plain(i) for i in re.findall(r'(?m)^import (\S+)', open(f).read())])
    return seen[m]
for i in re.findall(r'(?m)^import (\S+)', open('run/AggregateLists.lean').read()): plain(i)
print('\n'.join(home(m) + '.lake/build/ir/' + m.replace('.', '/') + '.c' for m in seen if seen[m]))
END
xargs lake env leanc -O2 -DNDEBUG -DLEAN_EXPORTING -shared -fPIC -o "$work/recorder.so" < "$work/native" || exit 2
ulimit -s unlimited
lake env lean --load-dynlib="$work/recorder.so" --tstack=900000 --run run/AggregateLists.lean "$dir"
