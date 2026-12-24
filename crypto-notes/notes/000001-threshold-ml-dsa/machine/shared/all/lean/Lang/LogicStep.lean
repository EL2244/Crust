import Lang.LogicRun
import Lang.ArraysMore
/-! The tactics vc_start, vc, vc!, vc_step, vc_split, vc_side, vc_call, vc_unroll. -/
namespace Threshold.Vc
open Lean Meta Elab Tactic
open Threshold.Lang hiding Expr check trace value loop

structure Cfg where
  naming : Bool := true
  split : Bool := false
  side : Refs

partial def endsInStop (c : Expr) : MetaM Bool := do
  let (k, a) ← ctor c
  if k == ``Stmt.stop then return true
  if k == ``Stmt.seq then return ← endsInStop a[1]!
  if k == ``Stmt.ite then return (← endsInStop a[1]!) && (← endsInStop a[2]!)
  return false
def lamPost (body : Expr) : Expr := mkLambda `vs .default lnat (mkLambda `as .default lvec (mkLambda `tr .default events body))
def nonlinear (v : Expr) : Bool := (v.find? fun x => x.isAppOf ``rd || x.isAppOf ``HAnd.hAnd || x.isAppOf ``HOr.hOr || x.isAppOf ``HXor.hXor ||
  x.isAppOf ``rotl || x.isAppOf ``ite || x.isAppOf ``bit || x.isAppOf ``HPow.hPow || x.isAppOf ``HMul.hMul).isSome

/-- One statement. none: the user has to act. -/
def stepWp (cfg : Cfg) (g : MVarId) (w : Wp) : TermElabM (Option (List MVarId)) := do
  let (k, a) ← ctor w.c
  let c := w.cx
  let simple (n : Name) (args : List (Name × Expr)) (T : Expr) : TermElabM (Option (List MVarId)) := do
    let m ← newGoal g T
    g.assign (← thm n ((`k, m) :: args ++ w.base)); return some [m.mvarId!]
  let setV (x : Nat) (v : Expr) := mkList nat (c.vs.setIfInBounds x v)
  let F (vs tr : Expr) := mkLambda `l .default lvec (mkApp3 w.Q vs (.bvar 0) tr)
  let one (i : Nat) (e : Option Expr) := (c.as.map fun _ => none).setIfInBounds i e
  match k with
  | ``Stmt.skip => simple ``wp_skip [] (w.post c.vsE c.asE w.tr)
  | ``Stmt.stop => simple ``wp_stop [] (mkApp w.H w.tr).headBeta
  | ``Stmt.seq =>
    simple ``wp_seq [(`a, a[0]!), (`b, a[1]!)] (mkWp w.O a[0]! c.vsE c.asE w.tr (lamPost (mkWp w.O a[1]! (.bvar 2) (.bvar 1) (.bvar 0) w.Q w.H)) w.H)
  | ``Stmt.set =>
    let x ← natOf a[0]!
    let (v, h) ← evalE c a[1]!
    let args := [(`x, a[0]!), (`v, v), (`e, a[1]!), (`h, h)]
    if !cfg.naming || v.isFVar || v.nat?.isSome || (isBit v).isSome then return ← simple ``wp_set args (w.post (setV x v) c.asE w.tr)
    let T ← withLocalDeclD `y nat fun y => do mkForallFVars #[y] (← mkArrow (mkNatEq y v) (w.post (setV x y) c.asE w.tr))
    let some [m] ← simple ``wp_let args T | unreachable!
    let n := (← names).1[x]!
    let (y, m) ← introAs m n
    let (hy, m) ← introAs m (pre "h" n)
    if nonlinear v then if let some (b, p) ← ub c.fs v then
      let m ← m.assert `b (mkNatLE (.fvar y) (num b)) (← thm ``ub_eq [(`x, .fvar y), (`y, v), (`b, num b), (`h, .fvar hy), (`hy, p)])
      return some [(← introAs m (pre "b" n)).2]
    return some [m]
  | ``Stmt.put =>
    let i ← natOf a[0]!
    let A := c.arr i
    let (n, p) ← sizeOf c.fs A
    let (j, hi) ← evalE c a[1]!
    let (v, he) ← evalE c a[2]!
    simple ``wp_put [(`a, a[0]!), (`j, j), (`v, v), (`n, n), (`i, a[1]!), (`e, a[2]!), (`A, A), (`ha, ← c.ha i), (`hn, p), (`hi, hi), (`he, he),
      (`hj, ← c.need (mkNatLT j n))] (w.post c.vsE (mkList vec (c.as.setIfInBounds i (mkApp3 (mkConst ``wr) A j v))) w.tr)
  | ``Stmt.ite =>
    let more := w.Q.getLambdaBody.isAppOf ``wp || w.Q.isAppOf ``unroll
    unless cfg.split || !more || (← endsInStop a[1]!) || (← endsInStop a[2]!) do return none
    let (v, h) ← evalE c a[0]!
    let (p1, p0, n, ex, ins) := match isBit v with
      | some (p, i) => (p, mkNot p, ``wp_iteBit, (`p, p), [i])
      | none => (mkApp3 (mkConst ``Ne [1]) nat v (num 0), mkNatEq v (num 0), ``wp_ite, (`v, v), [])
    let m1 ← newGoal g (← mkArrow p1 (mkWp w.O a[1]! c.vsE c.asE w.tr w.Q w.H))
    let m0 ← newGoal g (← mkArrow p0 (mkWp w.O a[2]! c.vsE c.asE w.tr w.Q w.H))
    g.assign (← thm n ([(`c, a[0]!), (`a, a[1]!), (`b, a[2]!), ex, (`h, h), (`k1, m1), (`k0, m0)] ++ w.base) ins)
    return some [(← introAs m1.mvarId! `hc).2, (← introAs m0.mvarId! `hc).2]
  | ``Stmt.call =>
    let n := a[0]!.appArg!.constName!.str "spec"
    unless (← getEnv).contains n do return none
    let s ← saveState; let old ← cfg.side.side.get
    match ← applyCall g w a (mkConst n) true with
    | some m => return some [m]
    | none => s.restore; cfg.side.side.set old; return none
  | ``Stmt.xof =>
    let (rs, hr) ← evalRegs c a[2]!
    let d ← evalS c a[1]!
    let parts := rs.map fun r => toL r.content
    let mut inp := mkList nat #[]
    let mut hi := mkConst ``cat_nil
    for i in (List.range parts.size).reverse do
      let b := rs[i]!.content
      if i + 1 == parts.size then
        inp := parts[i]!; hi ← thm ``cat_one [(`b, b), (`l, inp), (`h, rflE lnat inp)]
      else
        hi ← thm ``cat_more [(`b, b), (`c, rs[i + 1]!.content), (`bs, mkList vec (rs[i + 2:].toArray.map (·.content))), (`l, parts[i]!), (`m, inp),
          (`h, rflE lnat parts[i]!), (`h', hi)]
        inp := mkAppend nat parts[i]! inp
    let (kk, m) ← withLocalDeclD `y vec fun y => withLocalDeclD `h1 (mkNatEq (mkSize y) d.len) fun h1 =>
      withLocalDeclD `h2 (mkApp2 (mkConst ``Bnd) y (num 256)) fun h2 =>
      withLocalDeclD `h3 (mkApp3 (mkConst ``Eq [1]) lnat (toL y) (mkApp4 (mkConst ``stream) w.O a[0]! inp d.len)) fun h3 => do
        let (old, new, e) ← written c d y (some h1)
        let all := #[y, h1, h2, h3]
        let T ← mkForallFVars all (w.post c.vsE (mkList vec (c.as.set! d.a new)) w.tr)
        let m ← withLCtx (← g.getDecl).lctx (← g.getDecl).localInstances (newGoal g T)
        return (← mkLambdaFVars all (← castArrs (F c.vsE w.tr) (c.as.set! d.a old) (c.as.set! d.a new) (one d.a e) (mkAppN m all)), m.mvarId!)
    g.assign (← thm ``wp_xofI ([(`inp, inp), (`hi, hi), (`d, a[0]!), (`dst, a[1]!), (`parts, a[2]!), (`rs, mkList (mkConst ``Region) (rs.map (·.r))),
      (`bs, mkList vec (rs.map (·.content))), (`a, num d.a), (`o, d.off), (`n, d.len), (`b, d.content), (`A, c.arr d.a), (`hr, hr), (`hd, d.proof),
      (`ha, ← c.ha d.a), (`k, kk)] ++ w.base))
    let n := (← names).2[d.a]!
    let n := if d.whole then n else n.appendAfter "'"
    return some [← introsAs m #[n, pre "sz_" n, pre "bnd_" n, pre "xof_" n]]
  | ``Stmt.reveal =>
    let (v, h) ← evalE c a[1]!
    simple ``wp_reveal [(`x, a[0]!), (`v, v), (`e, a[1]!), (`h, h)]
      (w.post (setV (← natOf a[0]!) v) c.asE (snoc w.tr (mkApp2 (mkConst ``Ev.reveal) (mkConst ``Store) (mkList nat #[v]))))
  | ``Stmt.reveals | ``Stmt.commit =>
    let d ← evalS c a[0]!
    let s ← evalS c a[1]!
    let hn ← c.need (mkNatEq d.len s.len)
    let A := c.arr d.a
    let (n, p) ← sizeOf c.fs s.content
    let (old, new, e) ← written c d s.content (if n == d.len then some p else none)
    let args := [(`dst, a[0]!), (`src, a[1]!), (`a, num d.a), (`o, d.off), (`n, d.len), (`r, s.r), (`b, s.content), (`b', d.content), (`A, A),
      (`hd, d.proof), (`hs, s.proof), (`hn, hn), (`ha, ← c.ha d.a)]
    let news := c.as.set! d.a new
    if k == ``Stmt.commit then
      let S := news.getD (← natOf a[2]!) emptyVec
      let ev := mkApp2 (mkConst ``Ev.commit) (mkConst ``Store) (mkApp4 (mkConst ``Prod.mk [0, 0]) lnat lnat (toL new) (toL S))
      return ← simple ``wp_commit ((`s, a[2]!) :: (`A', new) :: (`S, S) :: (`hA, e.getD (rflE vec old)) :: (`hS, ← nth vec emptyVec news (← natOf a[2]!)) :: args)
        (w.post c.vsE (mkList vec news) (snoc w.tr ev))
    let tr' := snoc w.tr (mkApp2 (mkConst ``Ev.reveal) (mkConst ``Store) (toL s.content))
    let m ← newGoal g (w.post c.vsE (mkList vec news) tr')
    g.assign (← thm ``wp_reveals ((`k, ← castArrs (F c.vsE tr') (c.as.set! d.a old) news (one d.a e) m) :: args ++ w.base))
    return some [m.mvarId!]
  | ``Stmt.reply =>
    let x ← evalS c a[0]!
    let y ← evalS c a[1]!
    simple ``wp_reply [(`x, a[0]!), (`y, a[1]!), (`r, x.r), (`r', y.r), (`b, x.content), (`b', y.content), (`hx, x.proof), (`hy, y.proof)]
      (w.post c.vsE c.asE (snoc w.tr (mkApp3 (mkConst ``Ev.reply) (mkConst ``Store) (toL x.content) (toL y.content))))
  | _ => return none

partial def peel (tr base : Expr) : Option Expr :=
  if tr == base then none
  else if tr.isAppOfArity ``HAppend.hAppend 6 then
    match peel (tr.getArg! 4) base with
    | none => some (tr.getArg! 5)
    | some l => some (mkAppend evT l (tr.getArg! 5))
  else none

/-- Runs at most fuel statements on each path. -/
partial def run (cfg : Cfg) (fuel : Nat) (g : MVarId) : TermElabM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if t.isAppOfArity ``wp 7 then
    if fuel = 0 then return [g]
    let w ← getWp t cfg.side
    let isSeq := (← ctor w.c).1 == ``Stmt.seq
    match ← stepWp cfg g w with
    | none => return [g]
    | some gs => return (← gs.mapM (run { cfg with split := cfg.split && isSeq } (if isSeq then fuel else fuel - 1))).flatten
  if t.isAppOfArity ``unroll 10 then
    let a := t.getAppArgs
    let n ← natOf a[4]!
    if n = 0 then return ← run cfg fuel (← g.replaceTargetDefEq (mkApp3 a[6]! a[7]! a[8]! a[9]!).headBeta)
    let k ← natOf a[5]!
    let vs := mkList nat ((← listOf a[7]!).setIfInBounds (← natOf a[1]!) (num k))
    return ← run cfg fuel (← g.replaceTargetDefEq (mkWp a[0]! a[2]! vs a[8]! a[9]!
      (mkAppN t.getAppFn #[a[0]!, a[1]!, a[2]!, a[3]!, num (n - 1), num (k + 1), a[6]!]) a[3]!))
  if t.isAppOfArity ``And 2 then
    let l := t.appFn!.appArg!
    if l.isAppOfArity ``Eq 3 && l.getArg! 0 == events && l.getArg! 1 == l.getArg! 2 then
      let m ← newGoal g t.appArg!
      g.assign (mkApp4 (mkConst ``And.intro) l t.appArg! (rflE events (l.getArg! 1)) m)
      return ← run cfg fuel m.mvarId!
  if t.isAppOfArity ``Exists 2 && t.appArg!.isLambda && t.appArg!.bindingBody!.isAppOfArity ``And 2 then
    let l := t.appArg!.bindingBody!.appFn!.appArg!
    let close (v p : Expr) : TermElabM (List MVarId) := do
      let b := t.appArg!.bindingBody!.instantiate1 v
      let m ← newGoal g b.appArg!
      g.assign (mkApp4 (mkConst ``Exists.intro [1]) (t.getArg! 0) t.appArg! v (mkApp4 (mkConst ``And.intro) b.appFn!.appArg! b.appArg! p m))
      run cfg fuel m.mvarId!
    if l.isAppOfArity ``Val 4 && l.appArg! == .bvar 0 then
      let (v, p) ← evalE ⟨← listOf (l.getArg! 0), ← listOf (l.getArg! 1), l.getArg! 0, l.getArg! 1, ← facts cfg.side, cfg.side⟩ (l.getArg! 2)
      return ← close v p
    if l.isAppOfArity ``Eq 3 && l.getArg! 0 == events && (l.getArg! 2).isAppOfArity ``HAppend.hAppend 6 then
      let ms := (peel (l.getArg! 1) ((l.getArg! 2).getArg! 4)).getD (mkList evT #[])
      let p ← mkFreshExprSyntheticOpaqueMVar (l.instantiate1 ms) `side
      unless ← tryTac p.mvarId! (← `(tactic| simp only [List.append_assoc, List.append_nil])) do cfg.side.push p.mvarId!
      return ← close ms p
  return [← normGoal g t]

def onMain (f : MVarId → Refs → TermElabM (List MVarId)) : TacticM Unit := withMainContext do
  let side ← Refs.new
  let gs ← f (← getMainGoal) side
  let clean (g : MVarId) : MetaM MVarId := g.withContext do
    g.tryClearMany ((← getLCtx).foldl (fun a d => if d.userName.hasMacroScopes && d.type == nat then a.push d.fvarId else a) #[])
  replaceMainGoal (← (gs ++ (← (← side.side.get).filterM fun g => return !(← g.isAssigned)).toList).mapM (clean ·))
/-- The goal with a single statement at its head. -/
partial def single (g : MVarId) (side : Refs) : TermElabM (MVarId × Wp) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  unless t.isAppOfArity ``wp 7 do throwError "the goal is no wp"
  let w ← getWp t side
  if (← ctor w.c).1 == ``Stmt.seq then
    let some [m] ← stepWp { side } g w | unreachable!
    single m side
  else return (g, w)

elab "vc_start" : tactic => onMain fun g _ => do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let p := t.getArg! 0
  let g ← if t.isAppOf ``Proc.Gives then pure g else (·.2) <$> (← g.replaceTargetDefEq (← unfoldDefinition t)).intro `tr
  g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let t ← if t.isAppOf ``Proc.Gives then (·.headBeta) <$> unfoldDefinition t else pure t
  let a := t.getAppArgs
  let g ← g.replaceTargetDefEq (mkWp a[0]! (← ctor p).2[1]! (mkList nat ((← listOf a[2]!).map fun v => if v.rawNatLit? == some 0 then num 0 else v))
    (mkList vec (← (← listOf a[3]!).mapM fun v => do
      let v := v.headBeta
      if v.isAppOfArity ``zeros 1 then (match ← closed? v.appArg! with | some n => pure (mkApp (mkConst ``zeros) (num n)) | none => pure v) else pure v))
    a[4]! a[5]! a[6]!)
  let h := mkApp (mkConst ``Proc.head) p
  return [(← (← g.assert `names (mkApp (mkConst ``Names) h) (mkApp (mkConst ``Names.intro) h)).intro1P).2]
elab "vc" : tactic => onMain fun g side => run { side } 100000 g
/-- As vc, without names for the values of variables. -/
elab "vc!" : tactic => onMain fun g side => run { side, naming := false } 100000 g
elab "vc_step" n:(num)? : tactic => onMain fun g side => run { side } (n.elim 1 (·.getNat)) g
elab "vc_split" : tactic => onMain fun g side => run { side, split := true } 1 g
elab "vc_side" : tactic => withMainContext do
  let g ← getMainGoal
  if ← discharge (← facts (← Refs.new)) g then replaceMainGoal [] else throwError "vc_side failed"
elab "vc_call " t:term : tactic => onMain fun g side => do
  let (g, w) ← single g side
  let (k, a) ← ctor w.c
  unless k == ``Stmt.call do throwError "the next statement is no call"
  let e ← g.withContext do if t.raw.isIdent then Term.elabTerm (← `(@$(⟨t.raw⟩))) none else Term.elabTerm t none
  let some m ← g.withContext (applyCall g w a e false) | unreachable!
  return [m]
elab "vc_unroll" : tactic => onMain fun g side => do
  let (g, w) ← single g side
  let (k, a) ← ctor w.c
  unless k == ``Stmt.for do throwError "the next statement is no loop"
  let (l, hl) ← evalE w.cx a[1]!
  let (h, hh) ← evalE w.cx a[2]!
  let n := (← natOf h) - (← natOf l)
  let m ← newGoal g (mkAppN (mkConst ``unroll) #[w.O, a[0]!, a[3]!, w.H, num n, l, w.Q, w.cx.vsE, w.cx.asE, w.tr])
  g.assign (← thm ``wp_unroll ([(`i, a[0]!), (`l, l), (`h, h), (`n, num n), (`lo, a[1]!), (`hi, a[2]!), (`body, a[3]!), (`hl, hl), (`hh, hh),
    (`hn, rflN n), (`k, m)] ++ w.base))
  return [m.mvarId!]

end Threshold.Vc
