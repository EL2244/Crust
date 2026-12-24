import Lean
/-! Trusted. `open_calls g .. in f` defines `Of.f.calling`: the term of `f` with a parameter, named `g`, in place of each function `g`. -/
open Lean Meta Elab Command

elab "open_calls " gs:ident* " in " f:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverloadWithInfo f
  let gs ← gs.mapM fun g => realizeGlobalConstNoOverloadWithInfo g
  let n := `Sylvanite.Leak.Of ++ f ++ `calling
  withLocalDeclsDND (← gs.mapM fun g => return (g, (← getConstInfo g).type)) fun xs => do
    let v ← mkLambdaFVars xs ((← getConstInfoDefn f).value.replace fun e => (gs.findIdx? e.isConstOf).map (xs[·]!))
    addDecl <| .defnDecl <| mkDefinitionValEx n [] (← inferType v) v (.regular (getMaxHeight (← getEnv) v + 1)) .safe [n]
