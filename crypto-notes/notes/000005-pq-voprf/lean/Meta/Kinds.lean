import Meta.Hide
import Sylvanite.Proof.Leak.KindRules
/-!
Untrusted. The tactic `kwalk` takes goals `Only A t`, `Most A n t` and `Ret m P` apart. It uses `Kinds.f` or `Mosts.f` for a call of f
and adds `Gives.f` for its result, if these theorems exist, and leaves the side conditions.
-/
open Lean Meta Elab Tactic Aeneas.Std

namespace Sylvanite.Leak.KindPass
open Instrument Check Decl

partial def hd (t : Expr) : Expr :=
  let t := head t
  if let .letE _ _ v b _ := t then hd (b.instantiate1 v) else t

partial def pairs (g : MVarId) (a : FVarId) : MetaM MVarId := g.withContext do
  unless (← whnfR (← a.getType)).isAppOf ``Prod do return g
  let #[s] ← g.cases a | throwError "kwalk: pair"
  let g ← pairs s.mvarId s.fields[1]!.fvarId!
  pairs g s.fields[0]!.fvarId!

/-- Adds what is known of the result of a call. -/
def learn (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← h.getType)
  let some (_, m, a) := ty.eq? | return g
  let m := hd m
  let .const f _ := m.getAppFn | return g
  if f == ``lift || f == ``Result.ok then
    let e ← mkAppM ``Result.ok_injective #[← mkExpectedTypeHint (.fvar h) (← mkEq (← mkAppM ``Result.ok #[m.appArg!]) a)]
    let (e, g) ← (← g.assert `e (← inferType e) e).intro1P
    let g ← g.clear h
    return ← if a.appArg!.isFVar then subst g e else pure g
  let n := `Sylvanite.Leak.Gives ++ f.replacePrefix `sylvanite_core .anonymous |>.replacePrefix `Sylvanite.Leak.Gives.Aeneas.Std `Sylvanite.Leak.Gives
  unless (← getEnv).contains n do return g
  let l ← mkConstWithFreshMVarLevels n
  let (xs, _, r) ← forallMetaTelescope (← inferType l)
  unless ← isDefEq r.appFn!.appArg! m do return g
  let e ← instantiateMVars (mkApp2 (mkAppN l xs) a.appArg! (.fvar h))
  if e.hasExprMVar then throwError "kwalk: {n} is left open"
  let p := (← instantiateMVars (mkApp r.appArg! a.appArg!)).headBeta
  return (← (← g.assert `e p e).intro1P).2

partial def walk (g : MVarId) : TacticM (List MVarId) := g.withContext do
  let ty := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  let all (gs : List MVarId) := gs.flatMapM walk
  let rule (g : MVarId) (r : Name) : TacticM (List MVarId) := do all (← g.applyConst r)
  let bound (g : MVarId) : TacticM (List MVarId) := do
    let (a, g) ← g.intro1
    let g ← pairs g a
    let (h, g) ← g.intro1
    walk (← (← learn g h).tryClear h)
  let branch (g : MVarId) (t : Expr) : TacticM (List MVarId) := do
    let r ← whnfCore t
    if r != t then return ← walk (← g.replaceTargetDefEq (← g.withContext do
      pure (if !ty.isAppOf ``Ret then mkApp ty.appFn! r else mkApp2 ty.appFn!.appFn! r ty.appArg!)))
    all (← Split.splitMatch g t)
  if ty.isForall then
    let (a, g) ← g.intro1
    return ← walk (← pairs g a)
  if ty.isAppOf ``And && (ty.find? (·.isConstOf ``Only)).isSome then return ← rule g ``And.intro
  if ty.isAppOfArity ``Ret 3 then
    let m := hd ty.appFn!.appArg!
    let g ← g.replaceTargetDefEq (mkApp2 ty.appFn!.appFn! m ty.appArg!)
    if m.isAppOf ``Result.ok then
      let [g] ← g.applyConst ``Ret.pure | throwError "kwalk: ok"
      return ← walk (← g.replaceTargetDefEq (← instantiateMVars (← g.getType)).headBeta)
    if m.isAppOf ``Result.fail then return ← rule g ``Ret.fail
    if m.isAppOf ``Bind.bind then
      let x := hd m.appFn!.appArg!
      if x.isAppOf ``ite then
        let [a, b] ← (← g.applyConst ``Ret.bindIte).filterM fun g => return !(← g.isAssigned) | throwError "kwalk: if"
        return ← all [a, b]
      let [g] ← g.applyConst ``Ret.bind | throwError "kwalk: bind"
      return ← bound g
    if m.isAppOf ``ite then return ← rule g ``Ret.ite
    if m.isAppOf ``loop then return [g]
    if (← matchMatcherApp? m).isSome then return ← branch g m
    if let .const f _ := m.getAppFn then
      if f.getString! == "body" then
        return ← walk (← g.replaceTargetDefEq (mkApp2 ty.appFn!.appFn! (← unfoldDefinition m) ty.appArg!))
    let [g] ← g.applyConst ``Ret.last | throwError "kwalk: last"
    return ← bound g
  if ty.isAppOfArity ``Most 3 then
    let env ← getEnv
    let named (f : Name) := `Sylvanite.Leak.Mosts ++ (plainName f).replacePrefix `sylvanite_core .anonymous
    let heavy (e : Expr) := (e.find? fun x => x.isConst && (`Sylvanite.Leak.Of).isPrefixOf x.constName! &&
      env.contains (named x.constName!)).isSome
    let t := hd ty.appArg!
    let g ← g.replaceTargetDefEq (mkApp ty.appFn! t)
    let a := t.getAppArgs
    unless heavy t do return ← rule g ``Most.of
    for (k, r) in [(``Tr.pre, ``Most.pre), (``Tr.arm, ``Most.arm), (``Tr.call, ``Most.call), (``ite, ``Most.ite)] do
      if t.isAppOf k then return ← rule g r
    if t.isAppOf ``Tr.seq then
      let r := if !heavy a[1]! then ``Most.seqR else if heavy a[3]! then ``Most.seq else ``Most.seqL
      let [p, g] ← g.applyConst r | throwError "kwalk: seq"
      return (← walk p) ++ (← bound g)
    if (← matchMatcherApp? t).isSome then return ← branch g t
    let .const f _ := t.getAppFn | return [g]
    return ← if env.contains (named f) then g.applyConst (named f) else pure [g]
  unless ty.isAppOfArity ``Only 2 do return [g]
  let t := hd ty.appArg!
  let into (u : Expr) := do walk (← g.replaceTargetDefEq (mkApp ty.appFn! u))
  let g ← g.replaceTargetDefEq (mkApp ty.appFn! t)
  let a := t.getAppArgs
  if t.isAppOf ``List.nil then return ← rule g ``Only.nil
  if t.isAppOf ``List.cons then
    let [e, g] ← g.applyConst ``Only.cons | throwError "kwalk: cons"
    e.refl; return ← walk g
  for (k, r) in [(``Prim.ops, ``Only.ops), (``List.flatMap, ``Only.each), (``HAppend.hAppend, ``Only.append),
      (``Tr.pre, ``Only.pre), (``Tr.arm, ``Only.arm), (``Tr.call, ``Only.call), (``ite, ``Only.ite),
      (``Tr.loop, ``Only.loop₀)] do
    if t.isAppOf k then return ← rule g r
  if t.isAppOf ``Cost.ask then
    let m ← whnfR a[1]!
    return ← g.applyConst (if m.isAppOf ``Hash.hashIn || m.isAppOf ``Hash.streamIn then ``Only.tagged else ``Only.ask)
  if t.isAppOf ``Tr.seq then
    let x := hd a[2]!
    let [p, g] ← g.applyConst ``Only.seq | throwError "kwalk: seq"
    let ps ← walk p
    if x.isAppOf ``ite then
      return ps ++ (← all (← (← g.applyConst ``Ret.iteThen).filterM fun g => return !(← g.isAssigned)))
    return ps ++ (← bound g)
  if (← matchMatcherApp? t).isSome then return ← branch g t
  let .const f _ := t.getAppFn | return [g]
  if f == ``Prod.fst then
    let e ← withTransparency .default (whnf (mkAppN t.getAppFn a[:3]))
    if e.isAppOf ``Prod.fst then return [g]
    return ← into (mkAppN e a[3:])
  if (`Sylvanite.Leak.Prim).isPrefixOf f then return ← into (← unfoldDefinition t)
  unless (`Sylvanite.Leak.Of).isPrefixOf f do return [g]
  let p := plainName f
  let n := `Sylvanite.Leak.Kinds ++ p.replacePrefix `sylvanite_core .anonymous
  if (← getEnv).contains n then return ← rule g n
  if (← dictPos p).isEmpty then
    g.assign (mkApp3 (c ``Only.still) ty.appFn!.appArg! t (mkAppN (c (Hide.hideOf p)) a)); return []
  into (← unfoldDefinition t)

elab "kwalk" : tactic => do replaceMainGoal (← walk (← getMainGoal))

end Sylvanite.Leak.KindPass
