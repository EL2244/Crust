import NistP.Edge.ReadC
import NistP.Edge.System
/-!
# C that is read while Lean elaborates

`c_program N "gcc13 x86 optimised" "a.c" "b.h" ..` reads the first file, which may include the others by their names
and the headers of `System`, under the switches (`Switches.lean`), and defines `N : Program` as a term (`Texts.lean`);
with `like [M, ..]` after the name, functions and data that are the same in `M` are taken from there.
For statements over many switches, `cProgram switches T` is the reading of the texts `T` of `c_texts`.
-/
namespace NistP.Edge
open Lean Elab Command

def cProgram (switches : String) (texts : List (String × String)) : Program :=
  C.Program.ofC (C.switches switches) (texts ++ C.system)

syntax likes := &" like " "[" ident,* "]"

elab "c_program " n:ident lk:(likes)? sw:str files:str+ : command => do
  let likes ← ((lk.map (·.raw[2].getSepArgs)).getD #[]).toList.mapM fun m => liftCoreM (realizeGlobalConstNoOverload m)
  match C.reading (C.switches sw.getString) ((← readTexts files) ++ C.system) with
  | .ok r => liftCoreM (addProgram ((← getCurrNamespace) ++ n.getId) r.prog likes)
  | .error e => throwError e

end NistP.Edge
