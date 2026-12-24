#!/bin/bash
# Same.lean refuses a compiled theorem with another binder kind, bound name or cached flag.
cd "$(dirname "$0")/../.." && w=$(mktemp -d) || exit 1; t=$PWD/tools; trap 'rm -rf "$w"' EXIT; l() { tools/lk env bash -c "cd $w; lean $*"; }
echo 'theorem t.{u} (h : ∀ α : Sort u, ∀ x y : α, x = y) : ∀ β : Sort u, ∀ x y : β, y = x := fun β x y => (h β x y).symm' > $w/T.lean
l T.lean -o good; d=$(l --run $t/selftest/Forge.lean good same data); l --run $t/Same.lean T good same . || exit 1
for m in info name; do l --run $t/selftest/Forge.lean good $m $m; done
python3 -c 'import struct, sys; d = int(sys.argv[1]); b = open(sys.argv[2] + "/good", "rb").read(); p = struct.pack("<Q", d); assert p in b
open(sys.argv[2] + "/data", "wb").write(b.replace(p, struct.pack("<Q", d & ~(1 << 43))))' $d $w || exit 1
for m in info name data; do [ -s $w/$m ] && ! l --run $t/Same.lean T good $m . || { echo "same: accepted: $m"; exit 1; }; done
echo "same: selftest OK"
