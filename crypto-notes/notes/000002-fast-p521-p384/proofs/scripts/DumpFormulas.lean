import Lean
/-!
`lake env lean --run scripts/DumpFormulas.lean [MODULE ..]` (default `NistP.Formulas.All`) prints, one JSON line each,
what Lean has elaborated for the coordinate systems `NistP.Rep.*` and for `prog`, `correct`, `case1`, .., `rounds`, `cost`,
`fails`, `sharp`, `exactly`, `right1`, `wrong1`, .. of every formula, with the axioms met in the proofs. `formulas/tools/compare_lean.py` compares this with the formula files.
Instance arguments are left out of the trees if they are the standard ones, and reported otherwise.
-/
open Lean Meta

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def ours (env : Environment) (c : Name) : Bool :=
  ![`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible].contains (moduleOf env c).getRoot

/-- `ty` is the type that the place of the argument asks for, not that of the term, which may be a synonym. -/
def standard (inst ty : Expr) : StateRefT (Std.HashSet Expr) MetaM Bool := do
  if (← get).contains (.app inst ty) then return true
  let env ← getEnv
  if (inst.getUsedConstants.any fun c => ours env c && c != `NistP.Pt && c != `NistP.short
      && !(env.find? c matches some (.thmInfo _))) then return false
  let ok ← if ty.isAppOf ``Decidable then pure true else
    match ← synthInstance? ty with
    | some r => isDefEq inst r
    | none => pure false
  if ok then modify (·.insert (.app inst ty))
  return ok

partial def tree (e : Expr) : StateRefT (Std.HashSet Expr) MetaM Json := do
  let binder (tag : String) (n : Name) (bi : BinderInfo) (t b : Expr) := do
    let jt ← tree t
    withLocalDecl n bi t fun x => do
      return Json.arr #[tag, n.eraseMacroScopes.toString (escape := false), bi.isInstImplicit, jt, ← tree (b.instantiate1 x)]
  match e with
  | .mdata _ e => tree e
  | .letE _ _ v b _ => tree (b.instantiate1 v)
  | .lit (.natVal n) => return Json.arr #["n", toString n]
  | .fvar x => return Json.arr #["v", (← x.getUserName).eraseMacroScopes.toString (escape := false)]
  | .sort u => return Json.arr #["sort", u.isNeverZero && u.hasParam]
  | .forallE n t b bi => binder "pi" n bi t b
  | .lam n t b bi => binder "lam" n bi t b
  | _ =>
    let .const c _ := e.getAppFn | return Json.arr #["unknown"]
    let info ← getFunInfoNArgs e.getAppFn e.getAppNumArgs
    let mut out := #[Json.str c.toString]
    for a in e.getAppArgs, i in [0:e.getAppNumArgs] do
      if info.paramInfo[i]?.any (·.binderInfo.isInstImplicit) then
        let ty := (← whnf (← inferType (mkAppN e.getAppFn (e.getAppArgs.extract 0 i)))).bindingDomain!
        unless ← standard a ty do out := out.push (Json.arr #["unknown instance"])
      else out := out.push (← tree a)
    return Json.arr out

/-- The axioms met in the constants of this package; Mathlib's theorems are not entered. -/
partial def axiomsOf (env : Environment) (c : Name) : StateM (Std.HashMap Name NameSet) NameSet := do
  if let some s := (← get)[c]? then return s
  modify (·.insert c {})
  let some ci := env.find? c | return {}
  let mut s : NameSet := {}
  if ci matches .axiomInfo _ then s := s.insert c
  else if ours env c then
    for d in ci.getUsedConstantsAsSet do s := s ∪ (← axiomsOf env d)
  modify (·.insert c s)
  return s

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := if args.isEmpty then [`NistP.Formulas.All] else args.map String.toName
  let env ← importModules (mods.toArray.map fun m => { module := m }) {} (loadExts := true)
  let mut memo := {}
  for (c, ci) in env.constants.map₁.toList do
    let .str pre last := c | continue
    let isRep := pre == `NistP.Rep && ci matches .defnInfo _
    let own := pre.getPrefix == `NistP.Formulas
    let numbered (s : String) := last.startsWith s && (last.drop s.length).all Char.isDigit
    let isThm := own && (["correct", "rounds", "cost", "fails", "sharp", "exactly"].contains last || ["case", "right", "wrong"].any numbered)
    unless isRep || isThm || (own && last == "prog") do continue
    let e := if isThm then ci.type else ci.value?.getD (.sort .zero)
    let (ax, m) := (axiomsOf env c).run memo
    memo := m
    let (j, _) ← ((tree e).run' {} |>.run').toIO { fileName := "", fileMap := default, maxRecDepth := 100000, maxHeartbeats := 0 } { env }
    IO.println (Json.mkObj [("name", c.toString), ("module", (moduleOf env c).toString),
      ("theorem", (ci matches .thmInfo _ : Bool)), ("axioms", toJson (ax.toList.map toString)), ("tree", j)]).compress
  IO.println (Json.mkObj [("name", "modules"), ("module", toJson (env.header.moduleNames.filter (`NistP).isPrefixOf |>.map toString))]).compress
  for c in [`NistP.Pt, `NistP.IsAff, `NistP.short, `NistP.Slp.eval, `NistP.Schedule.fits, `NistP.Slp.cost] do
    unless env.contains c do continue
    IO.println (Json.mkObj [("name", c.toString), ("module", (moduleOf env c).toString)]).compress
