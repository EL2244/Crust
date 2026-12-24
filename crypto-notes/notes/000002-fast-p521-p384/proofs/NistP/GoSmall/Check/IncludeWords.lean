import NistP.Edge.Texts
import NistP.GoSmall.Check.ReadWords
/-! `program_value name := P` defines `name` as the program `P`, written out.  Not trusted: a theorem compares the two. -/
namespace NistP.GoSmall.Words
open Lean Elab Command

elab "program_value " n:ident " := " p:term : command => liftTermElabM do
  let P ← unsafe Meta.evalExpr Edge.Program (mkConst ``Edge.Program) (← instantiateMVars (← Term.elabTermEnsuringType p (mkConst ``Edge.Program)))
  Edge.addProgram ((← getCurrNamespace) ++ n.getId) P

end NistP.GoSmall.Words
