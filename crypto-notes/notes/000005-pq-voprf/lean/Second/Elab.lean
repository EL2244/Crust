import Aeneas
/-! The syntax that the second translation uses. Part of its meaning. -/
open Lean Meta Elab Aeneas.Std

namespace Second

/-- call% e is e if e has type Result _, and ok e if the model is a pure function. -/
elab "call% " e:term : term => do
  let v ← Term.elabTermAndSynthesize e none
  if (← whnfR (← inferType v)).isAppOf ``Result then return v else mkAppM ``Result.ok #[v]

/-- closed% e is e, elaborated outside the local context, which is faster. -/
elab "closed% " e:term : term => withLCtx {} {} do instantiateMVars (← Term.elabTermAndSynthesize e none)

/-- gen% f xs is f applied to xs in order, implicit or not. Instance arguments are synthesized, and implicit arguments whose
name starts with Clause are left to unification. -/
elab "gen% " f:ident xs:term:max* : term => do
  let mut e ← Term.mkConst (← realizeGlobalConstNoOverload f)
  let mut xs := xs.toList
  repeat
    let .forallE n t _ bi ← whnfR (← inferType e) | break
    if bi.isInstImplicit then e := mkApp e (← synthInstance t)
    else if bi.isImplicit && n.toString.startsWith "Clause" then e := mkApp e (← mkFreshExprMVar t)
    else if let x :: rest := xs then e := mkApp e (← Term.elabTermEnsuringType x t); xs := rest
    else break
  unless xs.isEmpty do throwError "too many arguments"
  return e

end Second
