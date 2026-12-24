#!/bin/bash
# build.sh: produces .lake/cases/run from Verifier.lean and the C code that lake wrote for each module beneath it, because whole
# signatures are too slow in the interpreter. Tactics make up most of that code; they never run and are compiled without optimisation. A
# single library function is replaced, ListN.fromList, which counts the rest of the list at each cell; the version below reads that count
# from the next cell. The number of jobs comes from JOBS.
set -euo pipefail
cd "$(dirname "$0")/.."
out=$PWD/.lake/cases
mkdir -p "$out"
lake build --log-level=error -q FaestRust
lake env lean -o "$out/Verifier.olean" -c "$out/Verifier.c" test/Verifier.lean
cat > "$out/Files.lean" <<'END'
import FaestRust.Funs
open Lean in
run_cmd for m in (← getEnv).header.moduleNames do
  unless m.getRoot ∈ [`Init, `Std, `Lean, `Lake] do
    IO.println s!"{m} {(((← findOLean m).withExtension "c").toString.replace "/lib/lean/" "/ir/")}"
END
{ echo "Verifier $out/Verifier.c"; lake env lean "$out/Files.lean"; } > "$out/files"
compile() {
  case $1 in Verifier | FaestRust.* | TfCore.* | Faest.* | Rep3.* | Potluck.* | Standards.* | Aeneas.Std.* | Aeneas.Data.*) level=-O2 ;; *) level=-O0 ;; esac
  [ "$out/$1.o" -nt "$2" ] || { leanc -c $level -DNDEBUG -o "$out/$1.tmp" "$2" && mv "$out/$1.tmp" "$out/$1.o"; }
}
export out; export -f compile
xargs -P "${JOBS:-$(nproc)}" -L 1 bash -c 'compile "$@"' - < "$out/files"
sed "s|^|$out/|; s| .*|.o|" "$out/files" > "$out/objects"
from=lp_aeneas_Aeneas_Data_ListN_ListN_fromList___redArg
cat > "$out/from.c" <<END
#include <lean/lean.h>
lean_object* __wrap_$from(lean_object* list) {
  if (lean_is_scalar(list)) return lean_box(0);
  lean_object* tail = __wrap_$from(lean_ctor_get(list, 1));
  lean_object* cell = lean_alloc_ctor(1, 3, 0);
  lean_inc(lean_ctor_get(list, 0));
  lean_ctor_set(cell, 0, lean_box(lean_is_scalar(tail) ? 0 : lean_unbox(lean_ctor_get(tail, 0)) + 1));
  lean_ctor_set(cell, 1, lean_ctor_get(list, 0));
  lean_ctor_set(cell, 2, tail);
  return cell;
}
END
leanc -O2 -o "$out/run" "$out/from.c" @"$out/objects" -Wl,--wrap=$from
