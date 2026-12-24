#!/bin/bash
# build.sh PROOFS_DIR: builds .lake/build/bin/hw (Lean without Mathlib, cc)
set -eo pipefail; cd "$(dirname "$0")"; ln -sfn "$1/NistP" NistP; ln -sfn "$1/../../000015-processor-model/lean/Isa" Isa; cp "$1/lean-toolchain" .
printf 'name = "hw"\n[[lean_lib]]\nname = "Isa"\n[[lean_lib]]\nname = "NistP"\n[[lean_lib]]\nname = "Ifma"\n[[lean_exe]]\nname = "hw"\nroot = "Hw"\nmoreLinkArgs = ["%s/hw.o"]\n' $PWD > lakefile.toml
cc -O2 -w -c -I"$(lean --print-prefix)/include" hw.c
objcopy --redefine-sym __isoc23_strtoul=strtoul hw.o      # the C library that Lean links against has only the older name
rm -f .lake/build/bin/hw* .lake/build/ir/Hw.c.o.*; lake build hw > build.log 2>&1 || { grep -A8 -E "^error" build.log | head -90; exit 1; }; strip .lake/build/bin/hw; ls -la .lake/build/bin/hw
