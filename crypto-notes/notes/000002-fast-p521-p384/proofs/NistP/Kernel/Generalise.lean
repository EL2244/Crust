import Lean
/-! # Opaque constants as variables

`generalise` copies what the named theorems reach and what mentions one of five opaque constants of `Fastp/FunsExternal`, under the prefix `Any`, with variables in their place.
The kernel checks each copy. -/
namespace Any
open Lean Elab Command Meta

def unknowns : Array Name := #[`arch.offered, `arch.assembly.machine, `system.line, `arch.mode, `arch.code]
def any (n : Name) : Name := Name.appendCore `Any n

/-- Says whether n mentions an unknown, in its type or, if it is no theorem, in its value; if so, adds its copy. -/
partial def copy (xs : Array Expr) (n : Name) : StateRefT (NameMap Bool) MetaM Bool := do
  if unknowns.contains n then return true
  if let some b := (← get).find? n then return b
  let env ← getEnv
  if env.contains (any n) then modify (·.insert n true); return true
  let m := env.header.moduleNames[(env.getModuleIdxFor? n).get!.toNat]!
  unless (`Fastp).isPrefixOf m || (`NistP.Small.Aeneas).isPrefixOf m do return false
  let all (e : Expr) : StateRefT (NameMap Bool) MetaM Bool := e.getUsedConstants.foldlM (fun b k => return (← copy xs k) || b) false
  let swap (e : Expr) (close : Array Expr → Expr → MetaM Expr) : StateRefT (NameMap Bool) MetaM Expr := do
    let s ← get
    let rec go (e : Expr) : Expr := e.replace fun
      | .const k l => match unknowns.idxOf? k with
        | some i => some xs[i]!
        | none => if s.find? k == some true then some (mkAppN (.const (any k) l) xs) else none
      | .proj k i e => if s.find? k == some true then some (.proj (any k) i (go e)) else none
      | _ => none
    close xs (go e)
  let b ← match ← getConstInfo n with
    | .ctorInfo c => copy xs c.induct
    | .recInfo r => copy xs r.getMajorInduct
    | .inductInfo i => do
      modify (·.insert n false)
      let cs ← i.ctors.mapM getConstInfo
      let b ← (i.type :: cs.map (·.type)).foldlM (fun b e => return (← all e) || b) false
      if b then
        modify (·.insert n true)
        let cs ← cs.mapM fun c => return (⟨any c.name, ← swap c.type (mkForallFVars · ·)⟩ : Constructor)
        addDecl (.inductDecl i.levelParams (i.numParams + xs.size) [⟨any n, ← swap i.type (mkForallFVars · ·), cs⟩] false)
      pure b
    | .defnInfo d => do
      let b := (← all d.type) || (← all d.value)
      if b then addDecl (.defnDecl { d with toConstantVal := ⟨any n, d.levelParams, ← swap d.type (mkForallFVars · ·)⟩, all := [any n], value := ← swap d.value (mkLambdaFVars · ·) })
      pure b
    | .thmInfo d => do
      let b ← all d.type
      if b then
        discard (all d.value)
        addDecl (.thmDecl { d with toConstantVal := ⟨any n, d.levelParams, ← swap d.type (mkForallFVars · ·)⟩, all := [any n], value := ← swap d.value (mkLambdaFVars · ·) })
      pure b
    | _ => pure false
  modify (·.insert n b)
  return b

elab "generalise " l:ident* : command => liftTermElabM do
  let ds ← unknowns.mapM fun n => return (Name.mkSimple n.getString!, (← getConstInfo n).type)
  let l ← l.mapM (realizeGlobalConstNoOverload ·)
  withLocalDeclsDND ds fun xs => ((l.forM fun n => discard (copy xs n) : StateRefT (NameMap Bool) MetaM Unit).run' {} : MetaM Unit)

/-- Proves a conjunction of equations by `Eq.refl`, which only the kernel checks. -/
def refls : Nat → Expr → MetaM Expr
  | 0, _ => failure
  | n + 1, t => do
    if let some (a, b) := t.and? then return mkApp4 (.const ``And.intro []) a b (← refls n a) (← refls n b)
    mkEqRefl t.appArg!
elab "refls" : tactic => do
  let g ← Tactic.getMainGoal
  g.assign (← refls 20 (← zetaReduce (← g.getType)))
/-- Proves that a structure of statements and its copy say the same, field by field, which only the kernel checks. -/
elab "alike" : tactic => do
  let g ← Tactic.getMainGoal
  let some (a, b) := (← instantiateMVars (← g.getType)).iff? | failure
  let way (a b : Expr) : MetaM Expr := do
    let ctor (e : Expr) : MetaM Expr := return mkAppN (.const (← getConstInfoInduct e.getAppFn.constName!).ctors.head! e.getAppFn.constLevels!) e.getAppArgs
    let r ← getConstInfoRec (mkRecName a.getAppFn.constName!)
    let minor ← forallTelescope (← inferType (← ctor a)) fun fs _ => do mkLambdaFVars fs (mkAppN (← ctor b) fs)
    return mkApp2 (mkAppN (.const r.name (r.levelParams.map fun _ => .zero)) a.getAppArgs) (.lam .anonymous a b .default) minor
  g.assign (mkApp4 (.const ``Iff.intro []) a b (← way a b) (← way b a))
end Any
