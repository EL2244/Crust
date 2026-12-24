import Meta.BoundWalk
/-! Untrusted. `bound_fact n : ∀ gs xs, hyps → a ≤ b ∧ ..` reads plain inequalities off the size predicates. -/
open Lean Meta Elab Command

namespace Sylvanite.Leak.Bound.An

elab "bound_fact " n:ident " : " stx:term : command => liftTermElabM do
  let ty ← Term.elabType stx
  Term.synthesizeSyntheticMVarsNoPostponing
  let ty ← instantiateMVars ty
  forallBoundedTelescope ty (some 4) fun gs rest => do
    glob.set ⟨gs, gs[0]!, some gs[3]!, ← getLCtx, ← getLocalInstances⟩
    tys.set {}; shapes.set {}; load
    forallTelescope rest fun xs g => do
      let ctx ← hyps xs
      let goals := (splitAnd (← canon g) dummy).map (·.1)
      let pf := conjMk goals (← goals.mapM fun g => (prove g #[] ctx : MetaM _))
      addDecl <| .thmDecl { toConstantVal := ⟨(← getCurrNamespace) ++ n.getId, [], ty⟩
                            value := ← instantiateMVars (← mkLambdaFVars (gs ++ xs) pf) }

end Sylvanite.Leak.Bound.An
