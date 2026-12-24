#!/bin/bash
# pingo.sh: evaluates the models of the two calls on floating point of the crate pingo (Pingo.lean) on records that its tests/laws.rs writes:
# the values of 16,256 pairs of words and the matrices of two rotations. Then it changes one number in each kind of record, and the run must fail.
# CODE names the folder code if it lies elsewhere. It needs the built ties. Exit 0 is a pass.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
(cd "${CODE:-$here/../../../../code}" && LAWS_RECORD=$work cargo test -q -p pingo --test laws > /dev/null)
export LEAN_PATH=${LEAN_PATH:-$(cd "$here/../.." && lake env printenv LEAN_PATH)}
run() { env -C "$here" lean --run "$here/Pingo.lean" "$@"; }
run "$work" matrix-0.txt matrix-641.txt || { echo fail; exit 1; }
sed -i '$ s/$/1/' "$work/matrix-0.txt"
if run "$work" matrix-0.txt; then echo fail; exit 1; fi
sed -i '7 s/$/1/' "$work/pairs.txt"
if run "$work"; then echo fail; exit 1; fi
echo pass
