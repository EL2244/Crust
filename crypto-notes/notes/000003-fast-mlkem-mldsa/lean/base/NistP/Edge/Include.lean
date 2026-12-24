import NistP.Edge.ReadC
import NistP.Edge.Switches
import NistP.Edge.System
/-!
# Parsing C during elaboration

`c_program N "switches" "a.c"` parses the file, which may include the headers of `System`, and defines `N : Program` as a term (`Texts.lean`).
-/
namespace NistP.Edge
open Lean Elab Command

elab "c_program " n:ident sw:str file:str : command => do
  match C.reading (C.switches sw.getString) ((file.getString, ← Isa.readSource file.getString) :: C.system) with
  | .ok r => liftCoreM (addProgram ((← getCurrNamespace) ++ n.getId) r.prog)
  | .error e => throwError e

end NistP.Edge
