#!/bin/bash
# needs.sh [FILE.S..]: builds the tool (Lean without Mathlib) and runs needs.py.  Needs x86-64 Linux, gcc, clang, GNU as and llvm-mc.
set -e; here=$(cd "$(dirname "$0")" && pwd); root=$(cd "$here/../../../.." && pwd); files=$(for f; do realpath "$f"; done)
w=${WORK:-$(mktemp -d)}; mkdir -p $w; cd $w; ln -sfn "$root/NistP" NistP; ln -sfn "$root/../../000015-processor-model/lean/Isa" Isa; cp "$root/lean-toolchain" .
printf 'name = "needs"\n[[lean_lib]]\nname = "NistP"\n[[lean_lib]]\nname = "Isa"\n[[lean_exe]]\nname = "needs"\nroot = "Main"\n' > lakefile.toml
printf 'import NistP.Edge.Isa.NeedsTest\ndef main := NistP.Edge.Isa.main\n' > Main.lean
${LAKE:-lake} build needs > build.log || { cat build.log; exit 1; }
python3 "$here/needs.py" $w/.lake/build/bin/needs $files
