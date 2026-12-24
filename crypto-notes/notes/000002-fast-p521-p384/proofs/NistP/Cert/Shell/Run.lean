import NistP.Cert.Shell.Tactic
import NistP.Cert.Shell.Basic
import NistP.Cert.Shell.Attr
/-!
# Functions that consist of calls and masks

`fn_run w [h₁, …]` goes through the statements of `hs`.  A call is replaced by the conclusion of the callee's
specification (hypotheses `c1_1, c1_2, …` for the first call), logic on masks by `Mask` facts (`m1, …`), selections
by `Sel` facts on lists of `w` words (`s1, …`); other statements stay as equations (`q1, …`).  It stops before a
statement whose preconditions `shell_disch` does not prove.
-/
namespace NistP.Shell
open Lean Meta Elab Tactic Isa

/-- A hypothesis, up to notation only. -/
macro "asm" : tactic => `(tactic| with_reducible assumption)

syntax "shell_disch" : tactic
macro_rules | `(tactic| shell_disch) => `(tactic| first
  | asm
  | with_reducible exact Mask.top
  | with_reducible exact Mask.bot
  | (with_reducible refine IsBytes.part (by asm) _ _ ?_; decide)
  | (with_reducible show (_ : Nat) ≤ _; decide))

register_option shell.trace : Bool := { defValue := false, descr := "report where fn_run stops" }

def fresh (pre : String) : MetaM Nat := do
  let mut k := 0
  for d in ← getLCtx do
    if let .str .anonymous s := d.userName then
      if s.startsWith pre then
        if let some n := (((s.drop pre.length).toString.splitOn "_").head!).toNat? then k := max k n
  return k + 1

/-- Replaces explicit constant lists by their names. -/
def foldConsts (e : Expr) : MetaM Expr := do
  let cs ← labelled `shell_const
  let mut tbl : List (List Nat × Name) := []
  let ns ← getCurrNamespace
  for c in cs do
    if ns.isPrefixOf c then
      tbl := ((← listOf (mkConst c)).map (fun w => (wLit? w).getD 0), c) :: tbl
  let rec lits : Nat → Expr → Option (List Nat)
    | 0, _ => none
    | n + 1, e => match e.getAppFnArgs with
      | (``List.cons, #[_, h, t]) => do pure ((← wLit? h) :: (← lits n t))
      | (``List.nil, _) => some []
      | _ => none
  return e.replace fun e =>
    if e.isAppOfArity ``List.cons 3 then (lits 1000 e).bind fun l => (tbl.lookup l).map mkConst else none

def disch (p : Expr) : TermElabM (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let s ← saveState
  let ns ← getCurrNamespace
  for c in ← labelled `shell_fact do
    if ns.isPrefixOf c then
      if ← withReducible (isDefEq p (← inferType (mkConst c))) then return some (mkConst c)
  try
    let gs ← Term.withoutErrToSorry (Tactic.run m.mvarId! (withoutRecover (evalTactic (← `(tactic| shell_disch)))))
    if gs.isEmpty then return some (← instantiateMVars m) else s.restore; return none
  catch _ => s.restore; return none

/-- Instantiates leading quantifiers and proves the premises. -/
partial def applyAll (prf : Expr) : TermElabM (Except Expr Expr) := do
  let t ← instantiateMVars (← inferType prf)
  match t with
  | .forallE _ d _ _ =>
    if ← isProp d then
      match ← disch d with
      | some q => applyAll (mkApp prf q)
      | none => return .error (← instantiateMVars d)
    else applyAll (mkApp prf (← mkFreshExprMVar d))
  | _ => return .ok (← instantiateMVars prf)

partial def noteAnd (g : MVarId) (pre : String) (k : Nat) (prf ty : Expr) : MetaM MVarId := do
  match ty.and? with
  | some (a, b) =>
    let (_, g) ← note g (Name.mkSimple s!"{pre}_{k}") a (mkApp3 (mkConst ``And.left) a b prf)
    noteAnd g pre (k + 1) (mkApp3 (mkConst ``And.right) a b prf) b
  | none => return (← note g (Name.mkSimple s!"{pre}_{k}") ty prf).2

def reduceNums (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[t, _, _, _, a, b]) =>
      if t.isConstOf ``Nat then
        if let (some x, some y) := (a.nat?, b.nat?) then return .done (lit (x + y))
      return .done e
    | (``Max.max, #[t, _, a, b]) =>
      if t.isConstOf ``Nat then
        if let (some x, some y) := (a.nat?, b.nat?) then return .done (lit (max x y))
      return .done e
    | _ => return .done e)

def findMask (w : Expr) : MetaM (Option Expr) := do
  if wLit? w == some (two64 - 1) then return some (mkConst ``Mask.top)
  if wLit? w == some 0 then return some (mkConst ``Mask.bot)
  let mut r := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Mask 2 && t.getArg! 0 == w then r := some d.toExpr
  return r

partial def runLoop (w : Nat) (specs : List (Nat × Expr)) (g : MVarId) (hs : FVarId) : TermElabM MVarId := do
  let s0 ← saveState
  let stop (m : MessageData) : TermElabM MVarId := do
    let m ← addMessageContext m
    s0.restore
    if shell.trace.get (← getOptions) then logInfo m
    return g
  let σ := (← g.withContext do instantiateMVars (← hs.getType)).getArg! 1
  let some (it, g1, hs1) ← pop g hs | return ← g.tryClear hs
  g1.withContext do
  match it with
  | .app _ f _ e =>
    let some h := specs.lookup f | stop m!"no specification for function {f}"
    let y := (← instantiateMVars (← inferType e)).getArg! 0
    let t ← instantiateMVars (← inferType h)
    let t ← if t.isForall then pure t else pure ((← unfoldDefinition? t (ignoreTransparency := true)).getD t).headBeta
    let .forallE _ _ b _ := t | throwError "specification: {t}"
    let ty := (b.instantiate1 y.appArg!).replace fun x =>
      if x.isAppOfArity ``Calls.fn 3 && x.appArg! == y.appArg! then some y else none
    let prf ← mkExpectedTypeHint (mkApp (← mkExpectedTypeHint h t) y.appArg!) ty
    let r ← normSub σ #[e] ty
    let prf ← match r.proof? with
      | some q => mkEqMP q prf
      | none => pure prf
    let prf ← mkExpectedTypeHint prf (← foldConsts r.expr)
    match ← applyAll prf with
    | .error p => stop m!"precondition of function {f}: {p}"
    | .ok q =>
      let ty ← reduceNums (← instantiateMVars (← inferType q))
      let g2 ← noteAnd g1 s!"c{← fresh "c"}" 1 (← mkExpectedTypeHint q ty) ty
      runLoop w specs (← g2.clear e.fvarId!) hs1
  | .op i o a b c e =>
    let A := atomE σ a; let B := atomE σ b
    let keep : TermElabM MVarId := do
      runLoop w specs (← g1.rename e.fvarId! (Name.mkSimple s!"q{← fresh "q" }")) hs1
    let add (pre : String) (p : Expr) : TermElabM MVarId := do
      let (_, g2) ← note g1 (Name.mkSimple s!"{pre}{← fresh pre}") (← inferType p) p
      runLoop w specs (← g2.clear e.fvarId!) hs1
    let selRun : TermElabM MVarId := do
      let isMux := o.isConstOf ``Op.mux
      let isAnd := o.isConstOf ``Op.and
      let x? ← findMask (if isAnd then B else A)
      let one (e : Expr) : MetaM Expr := match x? with
        | some x => mkAppM (if isAnd then ``Mask.pick' else if isMux then ``Mask.mux else ``Mask.sel) #[e, x]
        | none => mkAppM ``mux_sel #[e]
      let follows : Atom → Atom → Bool
        | .n u, .n v => u + 1 == v
        | _, _ => false
      -- a run of up to w selections under the same mask
      let mut items := [if isAnd then (i, a, Atom.c 0, e) else (i, b, c, e)]
      let mut g2 := g1; let mut h2 := hs1
      while items.length < w do
        let s1 ← saveState
        match ← pop g2 h2 with
        | some (.op j o' a' b' c' e', g3, h3) =>
          if o' == o && (if isAnd then b' == b else a' == a) && (!isMux || follows items.getLast!.2.1 b') then
            items := items ++ [if isAnd then (j, a', Atom.c 0, e') else (j, b', c', e')]; g2 := g3; h2 := h3
          else s1.restore; break
        | _ => s1.restore; break
      g2.withContext do
      let P := (← instantiateMVars (← inferType (← one e))).getArg! 1
      let k ← fresh "s"
      let mut g3 := g2
      if items.length == 1 then
        let p ← one e
        g3 := (← note g2 (Name.mkSimple s!"s{k}") (← inferType p) p).2
      else
        let p ← items.foldrM (fun (_, _, _, e) t => do mkAppM ``Sel.cons #[← one e, t])
          (mkApp (mkConst ``Sel.nil) P)
        let ty ← foldConsts (mkApp5 (mkConst ``Sel) (mkApp (mkConst ``List [0]) wTy) P
          (canonList σ (items.map fun t => atomE σ (.n t.1))) (canonList σ (items.map fun t => atomE σ t.2.1))
          (canonList σ (items.map fun t => atomE σ t.2.2.1)))
        let (sel, g4) ← note g2 (Name.mkSimple s!"s{k}") ty (← mkExpectedTypeHint p ty)
        g3 := g4
        let ns ← getCurrNamespace
        let mut j := 1
        for c in ← labelled `shell_sel do
          if ns.isPrefixOf c then
            let r ← g3.withContext do applyAll (← mkAppM c #[sel])
            if let .ok q := r then
              let ty ← g3.withContext do reduceNums (← instantiateMVars (← inferType q))
              g3 := (← g3.withContext do note g3 (Name.mkSimple s!"s{k}_{j}") ty (← mkExpectedTypeHint q ty)).2
              j := j + 1
      for t in items do g3 ← g3.clear t.2.2.2.fvarId!
      runLoop w specs g3 h2
    match o.getAppFn.constName!, ← findMask A, ← findMask B with
    | ``Op.and, some x, some y => add "m" (← mkAppM ``Mask.and #[e, x, y])
    | ``Op.or, some x, some y => add "m" (← mkAppM ``Mask.or #[e, x, y])
    | ``Op.xor, some x, some _ =>
      if wLit? B == some (two64 - 1) then add "m" (← mkAppM ``Mask.not #[e, x]) else keep
    | ``Op.and, some x, none => add "s" (← mkAppM ``Mask.pick #[e, x])
    | ``Op.and, none, y =>
      if (wLit? B).isSome || w == 0 then keep else
      if y.isSome then selRun else stop m!"mask of {A}?"
    | ``Op.tern, none, _ => if w == 0 then keep else stop m!"mask of {A}?"
    | ``Op.tern, some _, _ | ``Op.mux, _, _ => selRun
    | _, _, _ => keep
  | .cat _ _ e | .sel _ e =>
    if (← inferType e).isConstOf ``True then runLoop w specs (← g1.clear e.fvarId!) hs1 else
    runLoop w specs (← g1.rename e.fvarId! (Name.mkSimple s!"q{← fresh "q" }")) hs1

elab "fn_run " w:num " [" hs:term,* "]" : tactic => withMainContext do
  let mut specs := []
  for h in hs.getElems do
    let e ← Tactic.elabTerm h none
    let t ← instantiateMVars (← inferType e)
    let es ← match t.getAppFn.constName?.bind (getStructureInfo? (← getEnv)) with
      | some i => i.fieldNames.toList.mapM fun n => (mkProjection e n : MetaM Expr)
      | none => pure [e]
    for e in es do
      let t ← instantiateMVars (← inferType e)
      let some c := t.find? (·.isAppOfArity ``Calls.fn 2) | throwError "not about a called function: {t}"
      specs := (← natOf c.appArg!, e) :: specs
  let h ← getFVarId (mkIdent `hs)
  replaceMainGoal [← runLoop w.getNat specs (← getMainGoal) h]

/-- Names the constant lists in the goal. -/
elab "fold_consts" : tactic => withMainContext do
  let g ← getMainGoal
  replaceMainGoal [← g.replaceTargetDefEq (← foldConsts (← instantiateMVars (← g.getType)))]

end NistP.Shell
