import NistP.Small.Aeneas.Writers.Other
/-! # sim: walks a function and its shadow in step -/
namespace NistP.Small.Aeneas.Shadow
open Lean Meta Elab Tactic Parser.Term _root_.Aeneas _root_.Aeneas.Std

/-- Unfolds lets, matches and pairs at the head. -/
partial def head (e : Lean.Expr) : MetaM Lean.Expr := do
  let e ← whnfCore e
  if e.isAppOfArity ``uncurry 5 then
    let p ← whnf e.appArg!
    if p.isAppOfArity ``Prod.mk 4 then return ← head (e.appFn!.appArg!.beta #[p.appFn!.appArg!, p.appArg!])
  return e

theorem abs_make {α β} [Abs β α] (n l h) : abs (Std.Array.make (α := β) n l h) = l.map abs := congrArg _ (Array.make_val ..)
theorem abs_repeat {α β} [Abs β α] (n) (x : β) : abs (Std.Array.repeat n x) = List.replicate (abs n) (abs x) := by simp [abs]
theorem abs_length {α β n} [Abs β α] (a : Std.Array β n) : (abs a).length = abs n := by simp [abs]
theorem abs_eq {ty} (x y : UScalar ty) : abs (decide (x = y)) = decide (abs x = abs y) := decide_eq_decide.2 (UScalar.eq_equiv x y)
theorem abs_ne {ty} (x y : UScalar ty) : (x != y) = (abs x != abs y) := by simp [abs, bne, Bool.beq_eq_decide_eq, UScalar.eq_equiv]

macro "same" : tactic => `(tactic| first
  | rfl | assumption | (intro; rfl) | exact UScalar.eq_equiv _ _ | exact IScalar.eq_equiv _ _ | exact IScalar.lt_equiv _ _ | (simp only [abs, id, UScalar.eq_equiv, IScalar.eq_equiv]; rfl) | (intro b; cases b <;> rfl)
  | (simp only [fastp.comb.ONCE_PLACE, fastp.chains.CHAINS, abs_make, abs_repeat, abs_length, abs_eq, List.map_cons, List.map_nil]; try rfl) | (rw [abs_ne]; try rfl) | exact (UScalar.val_or ..).symm | exact UScalar.lt_equiv _ _ | simp [abs, bne, UScalar.eq_equiv])

def close (g : MVarId) : TacticM Unit := do
  unless ← g.isAssigned do
    let l ← try Tactic.run g (withoutRecover (evalTactic (← `(tactic| same)))) catch _ => pure [g]
    unless l.isEmpty do throwError "left {l}"

partial def apart (g : MVarId) (x : FVarId) : MetaM MVarId := g.withContext do
  unless (← whnfR (← x.getType)).isAppOf ``Prod do return g
  let #[r] ← g.cases x | throwError "pair"
  let g ← apart r.mvarId r.fields[0]!.fvarId!
  g.withContext do
    let some d := (← getLCtx).getFVarIds.back? | throwError "pair"
    let y := r.fields[1]!.fvarId!
    apart g (if (← getLCtx).contains y then y else d)

def atoms : List Name := [``drop63.sim, ``nat.sim, ``number.sim, ``size.sim, ``log.sim, ``subD.sim, ``shrD.sim, ``nextD.sim, ``xor.sim, ``steps.sim, ``addW.sim, ``subW.sim, ``reduceW.sim, ``mulW.sim, ``first.sim, ``halves.sim, ``bytes.sim, ``putW.sim, ``down4.sim, ``down16.sim, ``add.sim, ``addQ.sim, ``mul.sim, ``sub.sim, ``div.sim, ``rem.sim, ``divCeil.sim, ``shr.sim, ``shl.sim, ``shlI.sim, ``shlQ.sim, ``shlW.sim, ``subQ.sim, ``castU.sim, ``or.sim, ``and.sim,
  ``cast.sim, ``bool.sim, ``boolQ.sim, ``opens.sim, ``routed.sim, ``divides.sim, ``less.sim, ``min.sim, ``index.sim, ``update.sim, ``next.sim, ``nextI.sim, ``empty.sim, ``run.sim, ``elems.sim, ``word.sim, ``flush.sim, ``take.sim, ``save.sim]

partial def sim (g : MVarId) : StateRefT (List MVarId) TacticM Unit := g.withContext do
  let T ← instantiateMVars (← g.getType)
  let a := T.getAppArgs
  unless T.isAppOfArity ``Sim 8 do throwError "not Sim: {T}"
  let w ← whnf a[1]!
  let w := mkAppN w.getAppFn (← w.getAppArgs.mapM fun e => (whnf e : MetaM _))
  let y ← head a[5]!
  let x ← head a[6]!
  let g ← g.replaceTargetDefEq (mkAppN T.getAppFn (a.set! 1 w |>.set! 5 y |>.set! 6 x))
  let app (g : MVarId) (c : Name) := do g.apply (← mkConstWithFreshMVarLevels c) { newGoals := .nonDependentOnly }
  let plain := y.isAppOf ``Bind.bind || y.isAppOf ``ite || y.isAppOf ``Result.ok || (← matchMatcherApp? y).isSome
  if plain && a[7]!.getAppFn.isMVar then
    let blind := (← getLCtx).any (·.type.isAppOf ``Env.Blind)      -- the slices of such a function are the words for programs
    unless ← isDefEq a[7]! (← mkAppOptM ``upd #[a[3]!, none, toExpr blind, w]) do throwError "no world"
  if x.isAppOf ``fail then discard <| app g ``Sim.fail
  else if y.isAppOf ``Bind.bind && y.appFn!.appArg!.isAppOf ``lift && y.appFn!.appArg!.appArg!.isAppOf ``Complement.complement then
    let [k] ← app g ``Sim.skip | throwError "skip"
    sim k
  else if x.isAppOf ``Bind.bind && x.appFn!.appArg!.isAppOf ``Shadow.tail then
    let [k] ← app g ``Sim.tail | throwError "tail"
    sim (← k.intro1).2
  else if x.isAppOf ``Bind.bind && x.appFn!.appArg!.isAppOf ``Shadow.flat then
    let [h, k] ← app g ``Sim.flat | throwError "flat"
    discard <| Tactic.run h (evalTactic (← `(tactic| decide)))
    sim (← k.intro1).2
  else if y.isAppOf ``Bind.bind && y.appFn!.appArg!.isAppOf ``core.slice.index.Slice.index_mut then modify (g :: ·)
  else if y.isAppOf ``Bind.bind then
    let [h, k] ← app g ``Sim.bind | throwError "bind"
    sim h
    let (b, k) ← k.intro1
    sim (← apart k b)
  else if y.isAppOf ``ite then
    let [h, k, l] ← app g ``Sim.ite | throwError "ite"
    close h; sim k; sim l
  else if y.isAppOf ``Result.ok then
    let s ← Meta.saveState
    try for h in ← app g ``Sim.ok do close h
    catch _ => s.restore; for h in ← app g ``Sim.forget do close h
  else if let some m ← matchMatcherApp? y then
    for r in ← g.cases m.discrs[0]!.fvarId! do sim r.mvarId
  else if y.isAppOf ``Std.loop then
    let c ← mkConstWithFreshMVarLevels ``Sim.loop
    let (ms, _, t) ← forallMetaTelescope (← inferType c)
    let b := t.getAppArgs
    discard <| isDefEq b[5]! y
    for m in ms do
      if (← isClass? (← inferType m)).isSome then m.mvarId!.assign (← synthInstance (← inferType m))
    unless ← isDefEq b[7]! a[7]! <&&> isDefEq t (← g.getType) do throwError "loop"
    for m in ms do
      if (← inferType m).isConstOf ``Bool && !(← m.mvarId!.isAssigned) then m.mvarId!.assign (mkConst ``false)
    g.assign (mkAppN c ms)
    let (s, h) ← ms[13]!.mvarId!.intro1
    sim (← apart h s)
  else
    let own := match y.getAppFn.constName? with
      | some c => [c.replacePrefix `fastp `NistP.Small.Aeneas.Shadow ++ `sim]
      | none => []
    let hyps := (← getLCtx).foldl (init := []) fun l d => if d.userName == `ih then d.toExpr :: l else l
    let env ← getEnv
    for c in hyps ++ (← ((own ++ atoms).filter env.contains).mapM fun c => (mkConstWithFreshMVarLevels c : MetaM _)) do
      let s ← Meta.saveState
      let (ms, _, t) ← forallMetaTelescope (← instantiateMVars (← inferType c)).cleanupAnnotations
      let t := t.cleanupAnnotations
      let b := t.getAppArgs
      if ← withReducible (isDefEq b[5]! y) <&&> isDefEq b[0]! a[0]! <&&> isDefEq b[1]! w then
        for m in ms do
          if (← isClass? (← inferType m)).isSome then discard <| isDefEq m (← synthInstance (← inferType m))
        for m in ms do close m.mvarId!
        if (← instantiateMVars a[7]!).getAppFn.isMVar then discard <| isDefEq a[7]! b[7]!
        let [h, e, k] ← app g ``Sim.use | throwError "use"
        unless ← isDefEq (← h.getType) t do throwError "use"
        h.assign (mkAppN c ms)
        close e; close k
        return
      s.restore
    throwError "no lemma for {y}"

/-- Shadows have the shape of the translation. -/
@[term_elab «do»] def shadowDo : Term.TermElab := fun stx t => do
  let some t ← t.mapM instantiateMVars | throwUnsupportedSyntax
  let `(do $l) := stx | throwUnsupportedSyntax
  unless t.isAppOf ``M do throwUnsupportedSyntax
  _root_.Aeneas.Do.ElabM.execute (_root_.Aeneas.Do.elabDoSeq l) t

elab "sim" : tactic => do replaceMainGoal (← (sim (← getMainGoal)).run []).2

end NistP.Small.Aeneas.Shadow
