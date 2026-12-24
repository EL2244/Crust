import Meta.Fwd
/-! Untrusted. `quiet_theorem name : Quiet d` for a dictionary that `instrument` made. -/
open Lean Meta Elab Command

namespace Sylvanite.Leak.Fwd

elab "quiet_theorem " n:ident " : " t:term : command => liftTermElabM do
  let ty ← instantiateMVars (← Term.elabTermAndSynthesize t (mkSort 0))
  let d ← openDicts ty.appArg!
  let some g := (← unfoldDefinition ty).find? (·.isAppOfArity ``Good 3) | throwError "no bound"
  let (_, v) ← Decl.dictProof (← whnfR (← inferType d)) d g.appFn!.appArg!.nat? {}
  addDecl <| .thmDecl { toConstantVal := ⟨(← getCurrNamespace) ++ n.getId, [], ty⟩, value := ← instantiateMVars v }

end Sylvanite.Leak.Fwd
