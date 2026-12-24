import Lang.LogicExpr
/-! The symbolic execution of statements. -/
namespace Threshold.Vc
open Lean Meta Elab Tactic
open Threshold.Lang hiding Expr check trace value loop

def lnat : Expr := mkApp (mkConst ``List [0]) nat
def lvec : Expr := mkApp (mkConst ``List [0]) vec
def evT : Expr := mkApp (mkConst ``Ev) (mkConst ``Store)
def events : Expr := mkConst ``Events
def mkWp (O c vs as tr Q H : Expr) : Expr := mkAppN (mkConst ``wp) #[O, c, vs, as, tr, Q, H]
def toL (a : Expr) : Expr := if a == emptyVec then mkList nat #[] else mkApp2 (mkConst ``Array.toList [0]) nat a
def mkAppend (t a b : Expr) : Expr :=
  let l := mkApp (mkConst ``List [0]) t
  mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) l l l (mkApp2 (mkConst ``instHAppendOfAppend [0]) l (mkApp (mkConst ``List.instAppend [0]) t)) a b
def lit? (e : Expr) : Option (List Expr) := e.listLit?.map (·.2)
def snoc (tr ev : Expr) : Expr := match lit? tr with
  | some l => mkList evT (l.toArray.push ev)
  | none => mkAppend evT tr (mkList evT #[ev])

/-- Names of the variables and of the arrays of the procedure. -/
def names : MetaM (Array Name × Array Name) := do
  for d in ← getLCtx do
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Names 1 then
      let (_, h) ← ctor t.appArg!
      let nm (e : Expr) : MetaM Name := do
        let .lit (.strVal s) ← whnfD (← ctor e).2[0]! | throwError "name expected"
        return .mkSimple s
      return (← (← listOf h[2]!).mapM nm, ← ((← listOf h[3]!) ++ (← listOf h[4]!)).mapM nm)
  throwError "no mark Names in the context (begin with vc_start)"

/-- Introduces the next binder as n; an older n becomes n_0, n_1, ... -/
def introAs (g : MVarId) (n : Name) : MetaM (FVarId × MVarId) := g.withContext do
  let lctx ← getLCtx
  let mut g := g
  if let some d := lctx.findFromUserName? n then
    let i := (List.range 1000).find? fun i => (lctx.findFromUserName? (n.appendAfter s!"_{i}")).isNone
    g ← g.rename d.fvarId (n.appendAfter s!"_{i.getD 0}")
  g.intro n
def introsAs (g : MVarId) (ns : Array Name) : MetaM MVarId := ns.foldlM (fun g n => return (← introAs g n).2) g
def pre (p : String) (n : Name) : Name := if n.hasMacroScopes then n else .mkSimple (p ++ n.toString false)

/-- Beta reduction, and entries of list literals. -/
def norm (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
      if e.isHeadBetaTarget then return .visit e.headBeta
      if e.isAppOfArity ``outsOf 2 then return .visit (mkList vec (← listOf e))
      return .continue)
    (post := fun e => do
      if e.isAppOfArity ``List.getD 4 then
        if let (some l, some n) := (lit? (e.getArg! 1), (e.getArg! 2).nat? <|> (e.getArg! 2).rawNatLit?) then return .done (l.getD n (e.getArg! 3))
      return .continue)

/-- Replaces g by its normal form; entries of list literals are rewritten by equations. -/
def normGoal (g : MVarId) (t : Expr) : MetaM MVarId := do
  let t ← Meta.transform t (pre := fun e => do
    if e.isHeadBetaTarget then return .visit e.headBeta
    if e.isAppOfArity ``outsOf 2 then return .visit (mkList vec (← listOf e))
    return .continue)
  let found ← IO.mkRef (#[] : Array Expr)
  let idx (e : Expr) := (e.getArg! 2).nat? <|> (e.getArg! 2).rawNatLit?
  t.forEach' fun e => do
    if e.isAppOfArity ``List.getD 4 && !e.hasLooseBVars && (lit? (e.getArg! 1)).isSome && (idx e).isSome &&
        (e.getArg! 0 == nat || e.getArg! 0 == vec || (e.getArg! 0).isConstOf ``Vec) then
      found.modify fun a => if a.contains e then a else a.push e
      return false
    return true
  let gs ← found.get
  if gs.isEmpty then return ← g.replaceTargetDefEq t
  withLocalDeclsD (gs.map fun e => (`z, fun _ => pure (e.getArg! 0))) fun zs => do
    let M ← mkLambdaFVars zs (t.replace fun e => (gs.idxOf? e).map (zs[·]!))
    unless ← isTypeCorrect M do return ← g.replaceTargetDefEq (← norm t)
    let mut ty := gs.foldr (fun e r => mkForall `z .default (e.getArg! 0) r) (mkSort 0)
    let mut l := M; let mut r := M; let mut h := mkApp2 (mkConst ``Eq.refl [1]) ty M
    for e in gs do
      let es := ((lit? (e.getArg! 1)).getD []).toArray
      let i := (idx e).getD 0
      let v := es.getD i (e.getArg! 3)
      h := mkAppN (mkConst ``congr [1, 1]) #[e.getArg! 0, ty.bindingBody!, l, r, e, v, h, ← nth (e.getArg! 0) (e.getArg! 3) es i]
      l := mkApp l e; r := mkApp r v; ty := ty.bindingBody!
    let m ← withLCtx (← g.getDecl).lctx (← g.getDecl).localInstances do mkFreshExprSyntheticOpaqueMVar (← norm r.headBeta) (← g.getTag)
    g.assign (mkApp4 (mkConst ``Eq.mpr [0]) l r h m)
    return m.mvarId!

/-- From p : F news a proof of F olds, by equations between some entries. -/
def castArrs (F : Expr) (olds news : Array Expr) (eqs : Array (Option Expr)) (p : Expr) : MetaM Expr := do
  if eqs.all (·.isNone) then return p
  let mut l := mkList vec #[]; let mut m := l; let mut h := rflE lvec l
  for i in (List.range olds.size).reverse do
    h ← thm ``cons_eq [(`A, olds[i]!), (`B, news[i]!), (`l, l), (`m, m), (`h, eqs[i]!.getD (rflE vec olds[i]!)), (`h', h)]
    l := mkApp3 (mkConst ``List.cons [0]) vec olds[i]! l; m := mkApp3 (mkConst ``List.cons [0]) vec news[i]! m
  return mkApp4 (mkConst ``Eq.mpr [0]) (mkApp F l) (mkApp F m) (mkApp6 (mkConst ``congrArg [1, 1]) lvec (mkSort 0) l m F h) p

structure Wp where
  (O c tr Q H : Expr) (cx : Ctx)
def Wp.base (w : Wp) : List (Name × Expr) := [(`O, w.O), (`vs, w.cx.vsE), (`as, w.cx.asE), (`tr, w.tr), (`Q, w.Q), (`H, w.H)]
def Wp.post (w : Wp) (vs as tr : Expr) : Expr := (mkApp3 w.Q vs as tr).headBeta
def getWp (t : Expr) (side : Refs) : MetaM Wp := do
  let a := t.getAppArgs
  return ⟨a[0]!, a[1]!, a[4]!, a[5]!, a[6]!, ⟨← listOf a[2]!, ← listOf a[3]!, a[2]!, a[3]!, ← facts side, side⟩⟩
def newGoal (g : MVarId) (t : Expr) : MetaM Expr := do mkFreshExprSyntheticOpaqueMVar t (← g.getTag)

def evalRegs (c : Ctx) (xs : Expr) : TermElabM (Array RegE × Expr) := do
  let l ← listOf xs
  let rs ← l.mapM (evalS c)
  let reg := mkConst ``Region; let sl := mkConst ``Slice
  let mut p := mkApp2 (mkConst ``Regs.nil) c.vsE c.asE
  for i in (List.range l.size).reverse do
    p := mkAppN (mkConst ``Regs.cons) #[c.vsE, c.asE, l[i]!, rs[i]!.r, rs[i]!.content, mkList sl l[i+1:], mkList reg (rs[i+1:].toArray.map (·.r)),
      mkList vec (rs[i+1:].toArray.map (·.content)), rs[i]!.proof, p]
  return (rs, p)
def evalVals (c : Ctx) (es : Expr) : TermElabM (Array Expr × Expr) := do
  let l ← listOf es
  let vs ← l.mapM (evalE c)
  let mut p := mkApp2 (mkConst ``Vals.nil) c.vsE c.asE
  for i in (List.range l.size).reverse do
    p := mkAppN (mkConst ``Vals.cons) #[c.vsE, c.asE, l[i]!, vs[i]!.1, mkList (mkConst ``Lang.Expr) l[i+1:], mkList nat (vs[i+1:].toArray.map (·.1)), vs[i]!.2, p]
  return (vs.map (·.1), p)
/-- The array a after b is written to the region r: as the rule has it, as it is shown, and why they are equal. -/
def written (c : Ctx) (r : RegE) (b : Expr) (hb : Option Expr) : TermElabM (Expr × Expr × Option Expr) := do
  let A := c.arr r.a
  let old := mkApp3 (mkConst ``splice) A r.off b
  if r.whole then
    let hb ← match hb with
      | some h => pure (some h)
      | none => do let (n, p) ← sizeOf c.fs b; pure (if n == r.len then some p else none)
    if let some hb := hb then
      return (old, b, some (← thm ``splice_all [(`a, A), (`b, b), (`n, r.len), (`ha, (← sizeOf c.fs A).2), (`hb, hb)]))
  if r.len.nat? == some 0 then
    if let some hb := hb then return (old, A, some (← thm ``splice_empty [(`A, A), (`B, b), (`o, r.off), (`h, hb)]))
  return (old, old, none)

/-- Applies a contract to the call at the head of w. -/
def applyCall (g : MVarId) (w : Wp) (a : Array Expr) (contract : Expr) (auto : Bool) : TermElabM (Option MVarId) := do
  let same (x y : Expr) : TermElabM Bool := tryCatchRuntimeEx (isDefEq x y) fun _ => pure false
  let p := a[0]!.appArg!
  let (_, h) ← ctor a[0]!
  let ps ← listOf h[3]!
  let psE := mkList (mkConst ``Arr) ps
  let (xs, hv) ← evalVals w.cx a[4]!
  let (rs, hr) ← evalRegs w.cx a[5]!
  let reg := mkConst ``Region
  let mut hf := mkConst ``Fits.nil
  let mut outs := #[]
  for i in (List.range ps.size).reverse do
    let (_, f) ← ctor ps[i]!
    let (k, s) ← ctor f[3]!
    let rest := #[ps[i]!, rs[i]!.r, mkList (mkConst ``Arr) ps[i+1:], mkList reg (rs[i+1:].toArray.map (·.r))]
    let on := mkApp (mkConst ``Option [0]) nat
    if k == ``Option.none then hf := mkAppN (mkConst ``Fits.any) (rest ++ #[rflE on f[3]!, hf])
    else
      let n := num (← natOf s[1]!)
      hf := mkAppN (mkConst ``Fits.fix) (rest ++ #[n, rflE on f[3]!, ← w.cx.need (mkNatEq rs[i]!.len n), hf])
    if (← whnfD f[4]!).isConstOf ``Bool.true then outs := #[rs[i]!] ++ outs
  let (ms, _, concl) ← forallMetaTelescope (← instantiateMVars (← inferType contract))
  let shows := concl.isAppOfArity ``Proc.Shows 5
  unless shows || concl.isAppOfArity ``Proc.Does 5 do throwError "not a contract: {concl}"
  let c := concl.getAppArgs
  let xsE := mkList nat xs; let bsE := mkList vec (rs.map (·.content))
  unless ← withTransparency .instances (same c[0]! p <&&> same c[1]! w.O <&&> same c[2]! xsE <&&> same c[3]! bsE) do
    if auto then return none
    throwError "the contract is for{indentExpr c[2]!}{indentExpr c[3]!}\nbut the call has{indentExpr xsE}{indentExpr bsE}"
  unless auto do
    Term.synthesizeSyntheticMVarsNoPostponing
    for m in ← getMVarsNoDelayed contract do if (← m.getKind).isSyntheticOpaque then w.cx.side.push m
  for m in ms do
    let t ← instantiateMVars (← inferType m)
    if !(← m.mvarId!.isAssigned) && t.hasExprMVar && (← isProp t) then
      if let some (x, y) := eqOf t then if x.isAppOfArity ``Array.size 2 && !x.hasExprMVar && y.isMVar then
        let (n, q) ← sizeOf w.cx.fs x.appArg!
        y.mvarId!.assign n; m.mvarId!.assign q; continue
      for (t', q) in w.cx.fs do
        if ← withReducible (same t t') then m.mvarId!.assign q; break
  for m in ms do
    unless ← m.mvarId!.isAssigned do
      let t ← instantiateMVars (← inferType m)
      if auto && (t.hasExprMVar || !(← isProp t)) then return none
      m.mvarId!.setTag `pre
      unless (← isProp t) && (← discharge w.cx.fs m.mvarId!) do w.cx.side.push m.mvarId!
  let post ← instantiateMVars c[4]!
  let (vn, an) ← names
  let (xk, xa) ← ctor a[3]!
  let x? ← if xk == ``Option.some then some <$> natOf xa[1]! else pure none
  let decls := (outs.flatMap fun r => #[(`b, fun (_ : Array Expr) => pure vec), (`h, fun (fv : Array Expr) => pure (mkNatEq (mkSize fv.back!) r.len))]) ++
    #[(`r, fun _ => pure nat)] ++ (if shows then #[(`ms, fun _ => pure events)] else #[])
  let (k, g') ← withLocalDeclsD decls fun fv => do
    let bs := (List.range outs.size).toArray.map fun i => fv[2 * i]!
    let r := fv[2 * outs.size]!
    let out := mkLambda `j .default nat (mkApp4 (mkConst ``List.getD [0]) vec (mkList vec bs) (.bvar 0) emptyVec)
    let hT ← norm (if shows then mkApp3 post r out fv.back! else mkApp2 post r out)
    withLocalDeclD `hp hT fun hp => do
      let mut olds := w.cx.as; let mut news := olds; let mut eqs := olds.map fun _ => none
      for i in [:outs.size] do
        let o := outs[i]!
        if olds[o.a]! != w.cx.as[o.a]! then throwError "an array is written twice by this call"
        let (x, y, e) ← written w.cx o bs[i]! (some fv[2 * i + 1]!)
        let cur := mkList vec olds
        let e := some (← thm ``splice_nth [(`A, olds[o.a]!), (`B, bs[i]!), (`j, num o.a), (`o, o.off), (`l, cur), (`C, y),
          (`h, ← nth vec emptyVec olds o.a), (`e, e.getD (rflE vec x))])
        let x := mkApp3 (mkConst ``splice) (mkGetD vec cur o.a emptyVec) o.off bs[i]!
        olds := olds.set! o.a x; news := news.set! o.a y; eqs := eqs.set! o.a e
      let vs' := mkList nat (match x? with | some x => w.cx.vs.setIfInBounds x r | none => w.cx.vs)
      let tr' := if shows then mkAppend evT w.tr fv.back! else w.tr
      let all := fv.push hp
      let T ← mkForallFVars all (w.post vs' (mkList vec news) tr')
      let m ← withLCtx (← g.getDecl).lctx (← g.getDecl).localInstances (newGoal g T)
      let F := mkLambda `l .default lvec (mkApp3 w.Q vs' (.bvar 0) tr')
      return (← mkLambdaFVars all (← castArrs F olds news eqs (mkAppN m all)), m.mvarId!)
  g.assign (← thm (if shows then ``wp_callE else ``wp_call) ([(`p, p), (`x, a[3]!), (`args, a[4]!), (`arrs, a[5]!), (`ps, psE), (`xs, xsE),
    (`rs, mkList reg (rs.map (·.r))), (`bs, bsE), (`post, post), (`hps, rflE (mkApp (mkConst ``List [0]) (mkConst ``Arr)) psE), (`hn, rflN xs.size),
    (`hv, hv), (`hr, hr), (`hf, hf), (`hp, mkAppN contract ms), (`k, k)] ++ w.base))
  let nm := outs.flatMap fun o => let n := if o.whole then an[o.a]! else an[o.a]!.appendAfter "'"; #[n, pre "sz_" n]
  let rn ← match x? with | some x => pure vn[x]! | none => mkFreshUserName `r
  let g' ← introsAs g' (nm ++ #[rn] ++ (if shows then #[`ms] else #[]) ++ #[.mkSimple ("h_" ++ p.constName!.getString!)])
  let g' ← if x?.isNone then g'.withContext do g'.tryClear (← getLocalDeclFromUserName rn).fvarId else pure g'
  g'.withContext do
    let some d := (← getLCtx).lastDecl | return some g'
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isFVar then
      let r := t.getArg! 2
      if nm.contains (← (t.getArg! 1).fvarId!.getUserName) then if r.isAppOf ``slice || r.isAppOf ``splice || r.isAppOf ``wr || r.isAppOf ``zeros || r.isFVar then
        return some (← substCore g' d.fvarId (symm := false)).2
    return some g'

end Threshold.Vc
