import NistP.Read.Cuts
import Isa.Kernel.Eval
/-! # The copies in the form that the kernel runs.  Not trusted. -/
namespace NistP.Stage
open Lean Meta Elab Isa.Kernel
open Read (codes program)

initialize Isa.Kernelize.smallCache.modify fun c => [``Read.String.toList, ``Read.String.ofList, ``Read.String.join, ``Read.String.digits, ``Read.String.pieces,
  ``Read.String.splitOn, ``Read.String.startsWith, ``Read.String.endsWith, ``Read.String.contains, ``Read.Std.HashMap.insert, ``Read.Std.HashMap.erase, ``Read.decimal,
  ``Read.String.append, ``Read.digitsOf, ``Read.String.drop, ``Read.String.dropEnd].foldl (·.insert · false) c

/-- Other modules also make such forms of Lean's definitions; those made here are given separate names. -/
def apart (env : Environment) (c : Name) : Name :=
  if (`_kernel).isPrefixOf c then c
  else if env.mainModule == `NistP.Read.ForKernel then (if (`NistP.Read).isPrefixOf c then c else `NistP.Read.Kernel ++ c)
  else if env.contains (`NistP.Read.Kernel ++ c) then `NistP.Read.Kernel ++ c else `_forms ++ env.mainModule ++ c

/-- Runs `Copies.make`, and adds what it has added under the names that `apart` gives. -/
partial def make (cs : Array Name) : MetaM Unit := do
  let old ← getEnv
  for c in cs do Copies.make c
  let new ← getEnv
  setEnv old
  let apart := apart old
  let rec add (c : Name) : MetaM Unit := do
    if old.contains c || (← getEnv).contains (apart c) then return
    let some i := new.find? c | throwError "{c}"
    for d in i.getUsedConstantsAsSet do if d != c then add d
    let r (e : Expr) := e.replace fun | .const d us => if old.contains d then none else some (.const (apart d) us) | _ => none
    match i with
    | .defnInfo v => addDecl (.defnDecl { v with name := apart c, all := [apart c], type := r v.type, value := r v.value }); modifyEnv (addNoncomputable · (apart c))
    | .thmInfo v => addDecl (.thmDecl { v with name := apart c, all := [apart c], type := r v.type, value := r v.value })
    | _ => throwError "{c}"
  for c in cs do add (c ++ `k); add (c ++ `k_eq)

def formOf (c : Name) : MetaM Name := do
  if (← getEnv).contains (c ++ `k) then return c
  let k := apart (← getEnv) (c ++ `k)
  unless (← getEnv).contains k do make #[c]
  return k.getPrefix

/-- The term with these forms in it, and a proof that it equals `e`. -/
def forKernel (e : Expr) : MetaM (Expr × Expr) := do
  let ty ← inferType e
  let fit (gs : Array Expr) : MetaM Bool := do
    let t ← Isa.Kernelize.abstractConsts e gs
    isTypeCorrect t <&&> do isDefEq (← inferType t) (← Isa.Kernelize.arrows gs.toList ty)
  let all ← Isa.Kernelize.callees e
  let gs ← if ← fit all then pure all else all.foldlM (fun ok g => return if ← fit (ok.push g) then ok.push g else ok) #[]
  let t ← Isa.Kernelize.abstractConsts e gs
  let mut τ ← Isa.Kernelize.arrows gs.toList ty
  let mut (prf, l, r) := (mkApp2 (.const ``Eq.refl [← getLevel τ]) τ t, t, t)
  for g in gs do
    let c ← formOf g.constName!
    let (k, α) := (Expr.const (c ++ `k) g.constLevels!, τ.bindingDomain!)
    τ := τ.bindingBody!
    prf := mkApp8 (.const ``congr [← getLevel α, ← getLevel τ]) α τ l r k g prf (.const (c ++ `k_eq) g.constLevels!)
    l := l.beta #[k]; r := r.beta #[g]
  return (l, prf)

def roomy {α : Type} (x : TermElabM α) : TermElabM α :=
  withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) <| withOptions (Elab.async.set · false) x

elab "#for_kernel" : command => Command.liftTermElabM <| roomy <| withOptions (maxRecDepth.set · 1000000) do
  let env ← getEnv
  let mut cs := #[]
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    unless (`NistP.Read).isPrefixOf m && m != `NistP.Read.Deep do continue
    for c in d.constants do
      let .defnInfo v := c | continue
      if v.type.isForall && !c.name.isInternalDetail && (← findDeclarationRanges? c.name).isSome && !(← isInstance c.name) && !isAuxRecursor env c.name &&
          !isNoConfusion env c.name && !env.isProjectionFn c.name && !(v.type.getUsedConstants.any (`Lean).isPrefixOf) && !(← isErased v.type) &&
          ![``codes, ``Read.String.of, ``Read.Text.of, ``program, ``Read.NistP.Edge.C.reading, ``Read.NistP.Edge.C.unit, ``Read.NistP.Edge.C.tokens].contains c.name then
        cs := cs.push c.name
  make cs

end NistP.Stage
