/-
lean --run Regen.lean MODULE...: fails unless every Sylvanite.Leak.Of.f.tr and Of.f.sim of a translated f is what
lean/Meta/Instrument.lean and Simulate.lean make of f, every Of.f.given is Of.f.sim with its parameter for the calls of one function,
and every Of.f.calling is f with a parameter in place of each function that names one. Of.shake.tr and Of.shake.sim, which apply
generated terms to the library's permutation, are written by hand in TCB/Traces/{Core,Sims}.lean and are left out.
-/
import Meta.Simulate
open Lean Meta Sylvanite.Leak

/-- v is sim with the parameter for the calls of g, also inside the functions that have a `given`. -/
def given (v sim : Expr) (g : Name) : MetaM Bool := lambdaBoundedTelescope v 1 fun xs b => do
  let inner := v.getUsedConstantsAsSet
  let made := sim.replace fun e =>
    if e.isAppOf g then some xs[0]! else match e with
      | .const (.str q "sim") _ => if inner.contains (q.str "given") then some (mkApp (mkConst (q.str "given")) xs[0]!) else none
      | _ => none
  return xs.size == 1 && b == made

/-- v is f with the parameters for the functions whose names they bear. -/
partial def calling (v f : Expr) : Bool :=
  v == f || v.isLambda && f.getUsedConstants.contains v.bindingName! &&
    !v.getUsedConstants.contains v.bindingName! && calling (v.bindingBody!.instantiate1 (mkConst v.bindingName!)) f

unsafe def main (mods : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules ((mods ++ ["Meta.Simulate"]).toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  let go : MetaM (Nat × Nat) := do
    let mut n := 0; let mut bad := 0
    for (m, d) in env.header.moduleNames.zip env.header.moduleData do
      unless (`Sylvanite).isPrefixOf m do continue
      for c in d.constants do
        let .str p s := c.name | continue
        let f := p.replacePrefix `Sylvanite.Leak.Of .anonymous
        if f != p && c matches .defnInfo _ && !c.name.isInternalDetail && !(["tr", "sim", "dec", "given", "with", "calling"].contains s) then
          IO.println s!"not a name of lean/Meta: {c.name}"; bad := bad + 1
        if f != p && s == "given" && c matches .defnInfo _ then
          n := n + 1
          let ok ← match (env.find? (p.str "sim")).bind (·.value?) with
            | some sim => (.anonymous :: sim.getUsedConstants.toList).anyM (given c.value! sim)
            | none => pure false
          unless ok do IO.println s!"not generated: {c.name}"; bad := bad + 1
        if f != p && s == "calling" && c matches .defnInfo _ then
          n := n + 1
          unless (← Instrument.translated f) && ((env.find? f).bind (·.value?)).any (calling c.value!) do
            IO.println s!"not generated: {c.name}"; bad := bad + 1
        unless f != p && (s == "tr" || s == "sim") && f != `shake do continue
        n := n + 1
        let ok ← try pure ((← Instrument.translated f) &&
          c.value? == some (← if s == "tr" then Instrument.valueOf f else Simulate.valueOf f)) catch _ => pure false
        unless ok do IO.println s!"not generated: {c.name}"; bad := bad + 1
    return (n, bad)
  let ((n, bad), _) ← go.run'.toIO { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
  IO.println s!"traces: {n} checked, {bad} refused"
  return if bad == 0 then 0 else 1
