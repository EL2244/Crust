import KernelBlake3.Compression
import Lean
/-! The tactic `fast_hash` rewrites a goal so that the kernel can evaluate its hashes quickly. For each definition f that the goal
reaches and that calls the compression or the field product, it declares a copy f.fast that calls the versions on natural
numbers, with a proof of f = f.fast, and rewrites by these equations. The kernel checks every declaration and every step. -/
namespace KernelBlake3
open Lean Meta Elab Tactic

/-- e with each constant c of cs replaced by its copy, and a proof that the two are equal -/
def replaceAll (e : Expr) (cs : Array (Name × Name × Name)) : MetaM (Expr × Expr) := do
  let β ← inferType e
  let v ← getLevel β
  let mut cur := e
  let mut pf := mkApp2 (mkConst ``Eq.refl [v]) β e
  for (c, c', eq) in cs do
    let α := (← getConstInfo c).type
    let motive ← withLocalDeclD `f α fun x => mkLambdaFVars #[x] (cur.replace fun y => if y.isConstOf c then some x else none)
    let next := motive.bindingBody!.instantiate1 (mkConst c')
    let step := mkApp6 (mkConst ``congrArg [← getLevel α, v]) α β (mkConst c) (mkConst c') motive (mkConst eq)
    pf := mkApp6 (mkConst ``Eq.trans [v]) β e cur next pf step
    cur := next
  return (cur, pf)

/-- the copy of c and the equation, if c calls one of the three functions -/
partial def copy (c : Name) : StateRefT (NameMap (Option (Name × Name))) MetaM (Option (Name × Name)) := do
  if c == ``Leaf.cmp then return some (``cmpN, ``cmp_eq)
  if c == ``Cell.cmpHi then return some (``cmpHiN, ``cmpHi_eq)
  if c == ``TowerField.kmul then return some (``kmulN, ``kmul_eq)
  if let some r := (← get).find? c then return r
  let c' := c ++ `fast
  let eq := c ++ `fast_eq
  if (← getEnv).contains eq then return some (c', eq)
  let .defnInfo d ← getConstInfo c | return none
  modify (·.insert c none)
  let mut cs := #[]
  for g in d.value.getUsedConstants do
    if let some (g', e) ← copy g then cs := cs.push (g, g', e)
  if cs.isEmpty then return none
  let (v, pf) ← replaceAll d.value cs
  addDecl <| .defnDecl { d with name := c', value := v, all := [c'] }
  modifyEnv (addNoncomputable · c')
  addDecl <| .thmDecl { name := eq, levelParams := [], type := mkApp3 (mkConst ``Eq [← getLevel d.type]) d.type (mkConst c) (mkConst c'), value := pf }
  modify (·.insert c (some (c', eq)))
  return some (c', eq)

def copies (t : Expr) : StateRefT (NameMap (Option (Name × Name))) MetaM (Array (Name × Name × Name)) :=
  t.getUsedConstants.filterMapM fun g => return (← copy g).map fun r => (g, r.1, r.2)

/-- declares the copies ahead of the proofs that use them -/
elab "fast_copies " ids:ident* : command => Command.liftTermElabM do
  for i in ids do discard <| (copy (← realizeGlobalConstNoOverload i)).run' {}

elab "fast_hash" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let cs ← (copies t).run' {}
  let (t', pf) ← replaceAll t cs
  replaceMainGoal [← (← getMainGoal).replaceTargetEq t' pf]
end KernelBlake3
