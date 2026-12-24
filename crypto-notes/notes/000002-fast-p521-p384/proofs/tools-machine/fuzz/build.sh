#!/bin/bash
# build.sh DIR [ISA]: builds fuzzx and difftest in DIR (Lean without Mathlib), on the model of note 000015 or on the copy ISA of its folder Isa.
set -e; here=$(cd "$(dirname "$0")" && pwd); lean=$(cd "$here/../../../../000015-processor-model/lean" && pwd)
mkdir -p "$1"; cd "$1"; ln -sfn "${2:-$lean/Isa}" Isa; cp "$lean/lean-toolchain" "$lean/tools/Difftest.lean" "$here/Fuzz.lean" .
{ echo 'name = "fuzzx"'; grep ^leanOptions "$lean/lakefile.toml"
  printf '[[lean_lib]]\nname = "Isa"\n[[lean_exe]]\nname = "fuzzx"\nroot = "Fuzz"\nsupportInterpreter = true\n[[lean_exe]]\nname = "difftest"\nroot = "Difftest"\n'; } > lakefile.toml
${LAKE:-lake} build fuzzx difftest > build.log 2>&1 || { cat build.log >&2; exit 1; }
