import Second.Ref
import Second.Elab
/-! The tactic second. It is not trusted: the kernel checks its proofs. -/
open Lean Meta Elab Aeneas.Std

namespace Second

theorem iffDecide {p} [Decidable p] : (decide p = true) ↔ p := by simp
theorem iffNot {b : Bool} : ((!b) = true) ↔ ¬(b = true) := by simp
theorem iffBne {α} [BEq α] [LawfulBEq α] {a b : α} : ((a != b) = true) ↔ ¬(a = b) := by simp
theorem bneDecide {α} [BEq α] [LawfulBEq α] [DecidableEq α] {a b : α} : (a != b) = !decide (a = b) := by
  by_cases h : a = b <;> simp [h]
theorem knownL {α β γ : Type} {R : α → β → Prop} {m : Result γ} {x k b} (hm : m = .ok x) (h : Ref R (k x) b) : Ref R (m >>= k) b := by
  simpa [hm] using h
theorem iffFalse {b : Bool} : (b = false) ↔ ¬(b = true) := by simp
theorem sliceSet {α : Type} {s s' : Slice α} {i y} (h : s.update i y = .ok s') : s.set i y = s' := by
  simp only [Slice.update] at h; split at h <;> simp_all; exact h
theorem arraySet {α : Type} {n} {s s' : Aeneas.Std.Array α n} {i y} (h : s.update i y = .ok s') : s.set i y = s' := by
  simp only [Array.update] at h; split at h <;> simp_all; exact h
theorem sliceHas {α : Type} {s s' : Slice α} {i y} (h : s.update i y = .ok s') : ∃ x, s.index_mut_usize i = .ok (x, s.set i) := by
  have e : s[i]? = s.val[i.val]? := rfl
  simp only [Slice.update, Slice.index_mut_usize, Slice.index_usize, e] at *; split at h <;> simp_all
theorem arrayHas {α : Type} {n} {s s' : Aeneas.Std.Array α n} {i y} (h : s.update i y = .ok s') : ∃ x, s.index_mut_usize i = .ok (x, s.set i) := by
  simp only [Array.update, Array.index_mut_usize, Array.index_usize] at *; split at h <;> simp_all
theorem makeRepeat {α : Type} {n x l h} (e : ∀ y ∈ l, y = x) : Aeneas.Std.Array.make (α := α) n (x :: l) h = Aeneas.Std.Array.repeat n x := by
  have : x :: l = List.replicate n.val x := List.eq_replicate_iff.mpr ⟨h, by simpa using e⟩
  simp only [Aeneas.Std.Array.make, Aeneas.Std.Array.repeat, this]
theorem allNil {α : Type} {p : α → Prop} : (∀ y ∈ ([] : List α), p y) = True := by simp
theorem iffNeg {p q : Prop} (h : p ↔ q) : ¬p ↔ ¬q := not_congr h
theorem iffNegNeg {p q : Prop} (h : p ↔ ¬q) : ¬p ↔ q := by rw [h, not_not]
theorem sliceUpd {α : Type} {s : Slice α} {i p} (y) (h : s.index_mut_usize i = .ok p) : s.update i y = .ok (p.2 y) := by
  simp only [Slice.index_mut_usize, Slice.index_usize, Slice.update] at *
  have e : s[i]? = s.val[i.val]? := rfl
  rw [e] at h
  split <;> simp_all
  cases h; rfl
theorem sliceIdx {α : Type} {s : Slice α} {i p} (h : s.index_mut_usize i = .ok p) : s.index_usize i = .ok p.1 := by
  obtain ⟨x, hx, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact hx
theorem arrayUpd {α : Type} {n} {s : Aeneas.Std.Array α n} {i p} (y) (h : s.index_mut_usize i = .ok p) : s.update i y = .ok (p.2 y) := by
  simp only [Array.index_mut_usize, Array.index_usize, Array.update] at *
  split <;> simp_all
  cases h; rfl
theorem arrayIdx {α : Type} {n} {s : Aeneas.Std.Array α n} {i p} (h : s.index_mut_usize i = .ok p) : s.index_usize i = .ok p.1 := by
  obtain ⟨x, hx, h⟩ := bind_eq_ok h; cases Result.ok_injective h; exact hx

/-- Reduces lets, projections of constructors and of the crate's instances, id and beta-redexes, but not under binders. -/
partial def red (e : Expr) : MetaM Expr :=
  Meta.transform e (skipConstInApp := true) (pre := fun e => do
      if let .letE _ _ v b _ := e then return .visit (b.instantiate1 v)
      if e.isLambda || e.isForall || !e.isApp && !e.isProj then return .done e else return .continue)
    (post := fun e => do
      match e with
      | .proj _ i s => if let some (c, xs) ← constructorApp? s then return .done xs[c.numParams + i]! else return .done e
      | _ =>
      let f := e.getAppFn
      if f.isLambda then return .visit e.headBeta
      let .const n _ := f | return .done e
      let xs := e.getAppArgs
      if n == ``id && xs.size ≥ 2 then return .visit (mkAppN xs[1]! xs[2:])
      if let some p ← getProjectionFnInfo? n then
        if p.fromClass && n.getRoot == `sylvanite_core && xs.size > p.numParams then
          if let some e ← withTransparency .instances (unfoldProjInst? e) then return .visit e
        if xs.size > p.numParams then
          let s := xs[p.numParams]!
          if s.isAppOf p.ctorName then return .visit (mkAppN s.getAppArgs[p.numParams + p.i]! xs[p.numParams+1:])
      return .done e)

def same (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withNewMCtxDepth (withTransparency .instances (isDefEq a b))

def helper (n : Name) : Bool := n.components.any fun c => (c.toString.splitOn "_loop").length > 1

/-- Exposes the head of a program. -/
partial def nf (e : Expr) : MetaM Expr := do
  match e with
  | .mdata _ b => nf b
  | .letE _ _ v b _ => nf (b.instantiate1 (← red v))
  | _ =>
  let f := e.getAppFn
  let xs := e.getAppArgs
  if f.isLambda then return ← nf e.headBeta
  if f.isLet || f.isMData then return ← nf (mkAppN (← nf f) xs)
  let .const n _ := f | return e
  if n == ``uncurry && xs.size ≥ 5 then
    return ← nf (mkAppN xs[3]! (#[← red (← mkAppM ``Prod.fst #[xs[4]!]), ← red (← mkAppM ``Prod.snd #[xs[4]!])] ++ xs[5:]))
  if n == ``lift then return mkApp2 (mkConst ``Result.ok [0]) xs[0]! xs[1]!
  if let some m ← matchMatcherApp? e then
    let ds ← m.discrs.mapM fun d => do
      let d ← red d
      if (← whnfR (← inferType d)).isAppOf ``Prod && !d.isAppOf ``Prod.mk then
        mkAppM ``Prod.mk #[← mkAppM ``Prod.fst #[d], ← mkAppM ``Prod.snd #[d]]
      else pure d
    let e := { m with discrs := ds }.toExpr
    match ← withReducible (reduceMatcher? e) with
    | .reduced e => return ← nf e
    | _ => return e
  if helper n then
    if let some e ← delta? e then return ← nf e
  return e

structure Fact where
  lhs : Expr
  val : Expr
  prf : Expr
  deriving Inhabited

structure Ctx where
  facts : PersistentHashMap Expr Fact := {}
  all : List Fact := []
  props : List (Expr × Bool × Expr) := []
  ctors : List Fact := []
  deriving Inhabited

/-- A key under which two spellings of one call usually agree. -/
partial def key (e : Expr) : Expr := e.replace fun e =>
  let n := e.getAppFn.constName
  let k := e.getAppNumArgs
  if k == 2 && (`Aeneas).isPrefixOf n && (n.getString! == "ofNat" || n.getString! == "ofInt") then some e.appFn!
  else if k == 6 && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor,
      ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight].contains n then
    some (mkApp2 (mkConst n) (key e.appFn!.appArg!) (key e.appArg!))
  else none

def Ctx.add (c : Ctx) (f : Fact) : Ctx := { c with facts := c.facts.insert (key f.lhs) f, all := f :: c.all }

def ours (t : Expr) : MetaM (Option (ConstructorVal × List Level × Array Expr)) := do
  let t ← whnfR t
  let .const n us := t.getAppFn | return none
  unless isStructure (← getEnv) n && (n == ``Prod || !(`Aeneas).isPrefixOf n) do return none
  return some (getStructureCtor (← getEnv) n, us, t.getAppArgs)

def field (t : Expr) (i : Nat) (x : Expr) : MetaM Expr := do
  let t ← whnfR t
  let n := t.getAppFn.constName!
  return mkApp (mkAppN (mkConst (n ++ (getStructureFields (← getEnv) n)[i]!) t.getAppFn.constLevels!) t.getAppArgs) x

/-- Writes each variable whose type is a structure outside the Aeneas library as its fields. -/
def eta (e : Expr) : MetaM Expr := do
  red <| ← Meta.transform e (pre := fun x => do
    unless x.isFVar do return .continue
    let t ← whnfR (← inferType x)
    let some (c, us, args) ← ours t | return .done x
    return .done (mkAppN (mkConst c.name us) (args ++ (← (Array.range c.numFields).mapM (field t · x)))))

/-- Rewrites e with the conditions known on this path. -/
def Ctx.norm (c : Ctx) (e : Expr) : MetaM (Expr × Expr) := do
  let mut ts : SimpTheorems := {}
  for n in [``decide_not, ``Bool.decide_eq_true, ``decide_true, ``decide_false, ``Bool.not_true, ``Bool.not_false, ``ne_eq, ``eq_self, ``makeRepeat, ``List.forall_mem_cons, ``allNil, ``and_self, ``bneDecide,
      ``Bool.and_true, ``Bool.true_and, ``Bool.and_false, ``Bool.false_and, ``Bool.or_true, ``Bool.true_or, ``Bool.or_false, ``Bool.false_or] do
    ts ← ts.addConst n
  for f in c.ctors do ts ← ts.add (.other `c) #[] f.prf
  for f in c.all do
    if f.lhs.isAppOf ``Slice.update then ts ← ts.add (.other `u) #[] (← mkAppM ``sliceSet #[f.prf])
    if f.lhs.isAppOf ``Array.update then ts ← ts.add (.other `u) #[] (← mkAppM ``arraySet #[f.prf])
  for (a, p, h0) in c.props do
    let h := h0
    let isBool := a.isEq && a.appArg!.isConstOf ``true
    let h ← if isBool then (if p then pure h else mkAppM ``Bool.eq_false_of_not_eq_true #[h]) else if p then mkEqTrue h else mkEqFalse h
    if p && !isBool && a.isEq && !a.appArg!.hasFVar && a.appFn!.appArg!.hasFVar then ts ← ts.add (.other `e) #[] h0
    ts ← ts.add (.other `h) #[] h
  let (r, _) ← simp e (← Simp.mkContext { decide := false, proj := false, iota := false, zeta := false } #[ts] (← getSimpCongrTheorems))
  return (r.expr, ← r.getProof' e)

def Ctx.equal (c : Ctx) (a b : Expr) : MetaM (Option Expr) := do
  if ← same a b then return ← mkEqRefl a
  let ((a', p), (b', q)) := (← c.norm (← eta a), ← c.norm (← eta b))
  if ← same (← red a') (← red b') then return ← mkEqTrans p (← mkEqSymm q) else return none

partial def Ctx.find (c : Ctx) (m : Expr) (hard := true) : MetaM (Option Fact) := do
  let m ← red m
  if let some f := c.facts.find? (key m) then
    if ← same f.lhs m then return f
  for f in c.all do
    if f.lhs.getAppFn == m.getAppFn then
      if ← same f.lhs m then return f
  let xs := m.getAppArgs
  if hard then
    for f in c.all do
      if f.lhs.getAppFn == m.getAppFn then
        if let some h ← c.equal m f.lhs then return some { f with prf := ← mkEqTrans h f.prf }
  for (upd, im, lem) in [(``Slice.update, ``Slice.index_mut_usize, ``sliceUpd), (``Array.update, ``Array.index_mut_usize, ``arrayUpd)] do
    if m.isAppOf upd then
      if let some f ← c.find (mkAppN (mkConst im [0]) xs.pop) false then
        return some ⟨m, ← red (mkApp (← mkAppM ``Prod.snd #[f.val]) xs.back!), ← mkAppM lem #[xs.back!, f.prf]⟩
  for (upd, im, lem) in [(``Slice.update, ``Slice.index_mut_usize, ``sliceHas), (``Array.update, ``Array.index_mut_usize, ``arrayHas)] do
    if hard && m.isAppOf im then
      for f in c.all do
        if ← pure (f.lhs.isAppOf upd) <&&> same (mkAppN m.getAppFn f.lhs.getAppArgs.pop) m then
          let h ← mkAppM ``Classical.choose_spec #[← mkAppM lem #[f.prf]]
          return some ⟨m, (← inferType h).headBeta.appArg!.appArg!, h⟩
  for (ix, im, lem) in [(``Slice.index_usize, ``Slice.index_mut_usize, ``sliceIdx), (``Array.index_usize, ``Array.index_mut_usize, ``arrayIdx)] do
    if m.isAppOf ix then
      if let some f ← c.find (mkAppN (mkConst im [0]) xs) false then
        return some ⟨m, ← red (← mkAppM ``Prod.fst #[f.val]), ← mkAppM lem #[f.prf]⟩
  return none

/-- c is equivalent to an atom or to its negation. -/
partial def atom (c : Expr) : MetaM (Expr × Bool × Expr) := do
  let c ← red c
  let more (h : Expr) : MetaM (Expr × Bool × Expr) := do
    let (a, p, h') ← atom (← inferType h).appArg!
    return (a, p, ← mkAppM ``Iff.trans #[h, h'])
  if let some q := c.not? then
    let (a, p, h) ← atom q
    return (a, !p, ← mkAppM (if p then ``iffNeg else ``iffNegNeg) #[h])
  if let some (_, x, t) := c.eq? then
    if t.isConstOf ``false && !x.isConstOf ``false then return ← more (mkApp (mkConst ``iffFalse) x)
    if t.isConstOf ``true then
      if x.isAppOfArity ``decide 2 then return ← more (mkApp2 (mkConst ``iffDecide) x.appFn!.appArg! x.appArg!)
      if x.isAppOfArity ``not 1 then return ← more (mkApp (mkConst ``iffNot) x.appArg!)
      if x.isAppOfArity ``bne 4 then
        let xs := x.getAppArgs
        return ← more (← mkAppOptM ``iffBne #[xs[0]!, xs[1]!, none, xs[2]!, xs[3]!])
  return (c, true, ← mkAppM ``Iff.refl #[c])

def Ctx.assume (ctx : Ctx) (c : Expr) (pos : Bool) (h : Expr) : MetaM Ctx := do
  let (a, p, i) ← atom (if pos then c else mkNot c)
  return { ctx with props := (a, p, ← mkAppM ``Iff.mp #[i, h]) :: ctx.props }

def Ctx.decide (ctx : Ctx) (c : Expr) : MetaM (Option (Bool × Expr)) := do
  let (a, p, i) ← atom c
  let (_, _, j) ← atom (mkNot c)
  let fin (q : Bool) (h : Expr) : MetaM (Option (Bool × Expr)) := do
    return some (p == q, ← mkAppM ``Iff.mpr #[if p == q then i else j, h])
  if let some (_, x, y) := a.eq? then
    if x == y then return ← fin true (← mkEqRefl x)
    if x.isConstOf ``false && y.isConstOf ``true then return ← fin false (mkConst ``Bool.false_ne_true)
  for (b, q, h) in ctx.props do
    if ← same a b then return ← fin q h
  return none

/-- Introduces the first variable of the goal, taking tuples apart. -/
partial def introD (g : MVarId) : MetaM (Expr × MVarId) := g.withContext do
  let .forallE n t b _ ← g.getType | throwError "introD"
  let t' ← whnfR t
  if t'.isAppOfArity ``Prod 2 then
    let (α, β) := (t'.appFn!.appArg!, t'.appArg!)
    let pair (x y : Expr) := mkApp4 (mkConst ``Prod.mk [0, 0]) α β x y
    let h ← mkFreshExprSyntheticOpaqueMVar (.forallE n α (.forallE n β (b.instantiate1 (pair (.bvar 1) (.bvar 0))) .default) .default)
    g.assign (mkApp4 (mkConst ``Prod.rec [0, 0, 0]) α β (.lam n t b .default) h)
    let (x, g) ← introD h.mvarId!
    let (y, g) ← introD g
    return (pair x y, g)
  if t'.isConstOf ``Unit || t'.isConstOf ``PUnit then
    let h ← mkFreshExprSyntheticOpaqueMVar (b.instantiate1 (mkConst ``Unit.unit))
    g.assign (mkApp2 (mkConst ``PUnit.rec [0, 1]) (.lam n t b .default) h)
    return (mkConst ``Unit.unit, h.mvarId!)
  let (x, g) ← g.intro1
  return (mkFVar x, g)

/-- The paths into a value w of type t, with a name each, down to `fuel` levels of structures other than pairs. -/
partial def paths (w t : Expr) (nm : String) (fuel := 3) : MetaM (Array (Expr × String)) := do
  let env ← getEnv
  let mut out := #[(w, nm)]
  if let some (c, _, _) ← ours t then
    if fuel > 0 then
      for i in [0:c.numFields] do
        let x ← field t i w
        let n := if c.induct == ``Prod then nm else (getStructureFields env c.induct)[i]!.toString
        out := out ++ (← paths x (← inferType x) n (if c.induct == ``Prod then fuel else fuel - 1))
  return out

def parts (x : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut (x, out) := (x, #[])
  for _ in [1:n] do
    out := out.push (← mkAppM ``Prod.fst #[x]); x ← mkAppM ``Prod.snd #[x]
  return out.push x

structure Leaf where
  ctx : Ctx
  goal : MVarId
  v : Expr
  w : Expr
  deriving Inhabited

def bare (s : String) : String := (s.dropEndWhile Char.isDigit).toString

/-- Terms in w, over the outer context, that equal ds[l] when w is the value at leaf l; best first. -/
partial def solve (outer : LocalContext) (w : Expr) (ps : Array (Expr × String × Array Expr)) (ls : Array Leaf) (ds : Array Expr)
    (hint : String) : MetaM (Array Expr) := do
  let all (f : Nat → MetaM Bool) : MetaM Bool := (List.range ls.size).allM fun l => ls[l]!.goal.withContext (f l)
  let env ← getEnv
  let mut (good, rest) := (#[], #[])
  let t ← ls[0]!.goal.withContext (inferType ds[0]!)
  for (p, n, vs) in ps do
    if ← all fun l => do
        if t.isConstOf ``Bool && (← inferType vs[l]!).isConstOf ``Bool then return (← ls[l]!.ctx.equal ds[l]! vs[l]!).isSome
        same ds[l]! vs[l]! then
      if n == hint then good := good.push p else rest := rest.push p
  let mut out := good ++ rest
  let fixed := !ds[0]!.hasAnyFVar (!outer.contains ·) && (← all fun l => same ds[l]! ds[0]!)
  if out.isEmpty then
    if let some (c, us, args) ← ours t then
      let mut xs := #[]
      for i in [0:c.numFields] do
        let n := if c.induct == ``Prod then hint else (getStructureFields env c.induct)[i]!.toString
        let some x := (← solve outer w ps ls (← ds.mapM fun d => do red (← field t i d)) n)[0]? | break
        xs := xs.push x
      if xs.size == c.numFields && (!fixed || xs.any (·.containsFVar w.fvarId!)) then out := out.push (mkAppN (mkConst c.name us) (args ++ xs))
  if fixed then out := out.push ds[0]!
  if out.isEmpty && ds.all (·.isApp) then
    if let (some f, some x) := ((← solve outer w ps ls (ds.map (·.appFn!)) "")[0]?, (← solve outer w ps ls (ds.map (·.appArg!)) hint)[0]?) then
      out := #[mkApp f x]
  return out

def pathsAt (w : Expr) (names : Array String) (ls : Array Leaf) : MetaM (Array (Expr × String × Array Expr)) := do
  let mut ps := #[]
  for (x, n) in (← parts w names.size).zip names do ps := ps ++ (← paths x (← inferType x) n)
  ps.mapM fun (p, n) => return (p, n, ← ls.mapM fun l => l.goal.withContext (red (p.replaceFVar w l.w)))

def closeEq (ctx : Ctx) (g : MVarId) : MetaM Unit := g.withContext do
  let some (_, a, b) := (← instantiateMVars (← g.getType)).eq? | throwError "closeEq"
  let (a', b') := (← red a.headBeta, ← red b.headBeta)
  let some h ← ctx.equal a' b' | throwError "results differ:{indentExpr a'}\n{indentExpr b'}"
  g.assign h

abbrev M := StateRefT (Array (MVarId × Leaf)) MetaM

def bind? (e : Expr) : Option (Expr × Expr × Expr) :=
  if e.isAppOfArity ``Bind.bind 6 then some (e.getArg! 2, e.getArg! 4, e.getArg! 5) else none

def mkBind (e m : Expr) : Expr := mkApp2 e.appFn!.appFn! m e.appArg!
def okFn (t : Expr) := mkApp (mkConst ``Result.ok [0]) t
def isOk (e : Expr) := e.isAppOfArity ``Result.ok 2

/-- Applies the rule n to the arguments xs. The premises that follow become goals, up to the first one on which the
rest of the type depends. -/
def rule (g : MVarId) (n : Name) (xs : Array Expr) : MetaM (Array MVarId) := do
  let mut e := mkAppN (mkConst n) xs
  let mut t ← instantiateForall (← getConstInfo n).type xs
  let mut out := #[]
  while t.isForall && !t.bindingBody!.hasLooseBVars do
    let h ← mkFreshExprSyntheticOpaqueMVar t.bindingDomain!
    out := out.push h.mvarId!; e := mkApp e h; t := t.bindingBody!
  g.assign e
  return out

def attempt (x : M Unit) : M (Option Exception) := do
  let (s, ls) := (← saveState (m := MetaM), ← get)
  try x; return none catch e => restoreState (m := MetaM) s; set ls; return e

def discr? (m : Expr) : MetaM (Option Expr) := do
  let some a ← matchMatcherApp? m | return none
  let rec stuck (d : Expr) : Option Expr := if d.isAppOfArity ``Prod.mk 4 then none else some d
  return a.discrs.findSome? stuck

/-- A match on a number is a chain of tests. -/
def numbers (m : Expr) : MetaM (Option (Expr × Expr)) := do
  let some a ← matchMatcherApp? m | return none
  let #[d] := a.discrs | return none
  unless (← whnfR (← inferType d)).isAppOf ``UScalar do return none
  let pats ← forallTelescope (← getConstInfo a.matcherName).type fun hs _ =>
    (hs.extract (hs.size - a.alts.size)).mapM fun h => return (← inferType h).getForallBody.appArg!
  let chain (pats : Array Expr) (z : Expr) := (pats.zip a.alts).pop.foldrM (init := a.alts.back!.beta #[z]) fun (p, x) r => do
    mkAppM ``ite #[← mkEq z p, x.beta #[mkConst ``Unit.unit], r]
  let t ← withLocalDeclD `z (← inferType d) fun z => do mkForallFVars #[z] (← mkEq { a with discrs := #[z] }.toExpr (← chain pats z))
  let h ← mkFreshExprSyntheticOpaqueMVar t
  let ([], _) ← Elab.runTactic h.mvarId! (← `(tactic| (intro z; split <;> simp_all only [UScalar.mk.injEq, BitVec.reduceEq, if_true, if_false, imp_false, not_false_eq_true])))
    | throwError "match on a number"
  -- The same numbers as Aeneas writes them elsewhere.
  let ty := (← whnfR (← inferType d)).appArg!
  let lits ← pats.pop.mapM fun p => Term.TermElabM.run' do
    let n := p.appArg!.appArg!
    let t ← mkAppM ``LE.le #[n, mkApp (mkConst ``UScalar.cMax) ty]
    let h ← Term.elabTermAndSynthesize (← `((by decide +kernel))) t
    return mkApp2 (mkConst (`Aeneas.Std ++ ty.constName!.componentsRev.head! ++ `ofNat)) n (← instantiateMVars h)
  let new ← chain (lits.push d) d
  return some (new, ← mkExpectedTypeHint (mkApp h d) (← mkEq m new))

mutual
partial def leaf (ctx : Ctx) (g : MVarId) : M Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).headBeta
  if t.isAppOf ``Ref then return ← run ctx (← g.replaceTargetDefEq t)
  if let some (_, v, r) := t.eq? then
    if r.getAppFn.isMVar then return ← modify (·.push (r.getAppFn.mvarId!, ⟨ctx, ← g.replaceTargetDefEq t, ← red v, ← red r.appArg!⟩))
    return ← closeEq ctx (← g.replaceTargetDefEq t)
  let #[α, β, σ, τ, f, R, v, w] := t.getAppArgs | throwError "leaf {t}"
  let (v, w) := (← red v, ← red w)
  if v.getAppFn.constName != w.getAppFn.constName then throwError "one loop goes on and the other ends"
  let n := if v.isAppOf ``ControlFlow.cont then ``stepCont else ``stepDone
  leaf ctx (← rule g n #[α, β, R, σ, τ, f, v.appArg!, w.appArg!])[0]!

partial def cases (ctx : Ctx) (g : MVarId) (d : Expr) : M Unit := do
  let t ← instantiateMVars (← g.getType)
  let dt ← whnfR (← inferType d)
  let .const n us := dt.getAppFn | throwError "cases"
  let info ← getConstInfoInduct n
  if (`Aeneas.Std.UScalar) == n then throwError "match on a number"
  let motive ← withLocalDeclD `z dt fun z => do
    mkLambdaFVars #[z] (← mkArrow (← mkEq d z) (t.replace fun e => if e == d then some z else none))
  let mut e := mkApp2 (mkAppN (mkConst (n ++ `casesOn) (0 :: us)) dt.getAppArgs) motive d
  let mut gs := #[]
  for _ in info.ctors do
    let h ← mkFreshExprSyntheticOpaqueMVar (← Core.betaReduce (← whnfCore (← inferType e)).bindingDomain!)
    gs := gs.push h.mvarId!; e := mkApp e h
  g.assign (mkApp e (← mkEqRefl d))
  for (g, c) in gs.zip info.ctors.toArray do
    let mut g := g
    for _ in [0:(← getConstInfoCtor c).numFields] do g := (← introD g).2
    let (h, g') ← g.intro1
    let v := (← g'.withContext (inferType (mkFVar h))).appArg!
    run { ctx with ctors := ⟨d, v, mkFVar h⟩ :: ctx.ctors } g'

/-- Proves that m and n agree up to a function found from the places where they end, then goes on with k and l. -/
partial def meet (ctx : Ctx) (g : MVarId) (xs : Array Expr) (γ δ m n k l : Expr) (go : MVarId → M Unit) : M (Option MVarId) := do
  let r ← IO.mkRef none
  let e ← attempt do
    let f ← mkFreshExprSyntheticOpaqueMVar (← mkArrow δ γ)
    let gs ← rule g ``join (#[xs[0]!, xs[1]!, γ, δ, xs[2]!, m, n, k, l, f])
    go gs[0]!
    let ls := (← get).filterMap fun (i, x) => if i == f.mvarId! then some x else none
    modify (·.filter (·.1 != f.mvarId!))
    if ls.isEmpty then throwError "no end"
    let outer ← getLCtx
    let fn ← withLocalDeclD `w δ fun w => do
      let some x := (← solve outer w (← pathsAt w #[""] ls) ls (ls.map (·.v)) "")[0]? | throwError "no function"
      mkLambdaFVars #[w] x
    f.mvarId!.assign fn
    for x in ls do closeEq x.ctx x.goal
    run ctx (← introD gs[1]!).2
    r.set (some ())
  if e.isNone then return none
  return some g

partial def loopM (ctx : Ctx) (g : MVarId) : M Unit := g.withContext do
  let #[α, β, R, a, b] := (← instantiateMVars (← g.getType)).getAppArgs | throwError "loops"
  let (#[σ, _, p, s], #[τ, _, q, t]) := (a.getAppArgs, b.getAppArgs) | throwError "loops"
  let mine := ((q.bindingName!.toString (escape := false)).splitOn "'").head!.splitOn ","
  let rec names : Expr → List String
    | .lam n _ b _ => bare (n.eraseMacroScopes.toString (escape := false)) :: names b
    | _ => []
  let theirs := if (← matchMatcherApp? p.bindingBody!).isSome then names p.bindingBody!.appArg! else names p |>.take 1
  let ls := #[Leaf.mk ctx g s (← red t)]
  let outer ← getLCtx
  let fs ← withLocalDeclD `w τ fun w => do
    let ps ← pathsAt w mine.toArray ls
    let mut acc : Array (List Expr) := #[[]]
    for (d, n) in (← parts s theirs.length).zip theirs.toArray do
      let cs ← solve outer w ps ls #[← red d] n
      acc := acc.flatMap fun xs =>
        let (old, new) := cs.partition xs.contains
        (new ++ old).map (· :: xs)
      acc := acc.extract 0 12
    acc.mapM fun xs => do mkLambdaFVars #[w] (← xs.tail.foldlM (fun r x => mkAppM ``Prod.mk #[x, r]) xs.head!)
  let mut err := none
  for f in fs do
    let e ← attempt do
      let gs ← rule g ``loops #[α, β, R, σ, τ, f, p, q, s, t]
      closeEq ctx gs[0]!
      run ctx (← introD gs[1]!).2
    if e.isNone then return
    err := err <|> e
  if let some e := err then throw e else throwError "no map between the loop states{indentExpr s}\n{indentExpr t}"

partial def run (ctx : Ctx) (g : MVarId) : M Unit := do
  let mut (ctx, g) := (ctx, g)
  repeat
    let some next ← g.withContext (step ctx g) | return
    (ctx, g) := next

partial def step (ctx : Ctx) (g : MVarId) : M (Option (Ctx × MVarId)) := do
  let #[α, β, R, a, b] := (← g.getType).getAppArgs | throwError "step"
  let (a, b) := (← nf a, ← nf b)
  let go (n : Name) (xs : Array Expr) : M (Option (Ctx × MVarId)) := return some (ctx, (← rule g n xs)[0]!)
  if a.isAppOf ``Result.fail then discard <| rule g ``failL #[α, β, R, a.appArg!, b]; return none
  -- The left side runs as far as it can.
  let mut stuck := none
  if let some (γ, m, k) := bind? a then
    let m ← nf m
    if m.isAppOf ``Result.fail then discard <| rule g ``failBindL #[α, β, γ, R, m.appArg!, k, b]; return none
    if isOk m then return ← go ``okL #[α, β, γ, R, ← red m.appArg!, k, b]
    if let some (γ', m', f) := bind? m then return ← go ``assocL #[α, β, γ', γ, R, m', f, k, b]
    if let some (m', h) ← numbers m then
      return ← go ``congrL #[α, β, R, mkBind a m, mkBind a m', b, ← mkCongrArg (.lam `z (← inferType m) (mkBind a (.bvar 0)) .default) h]
    if let some d ← discr? m then
      if let some c ← ctx.ctors.findM? (same ·.lhs d) then
        let fn ← withLocalDeclD `z (← inferType d) fun z => mkLambdaFVars #[z] ((mkBind a m).replace fun e => if e == d then some z else none)
        return ← go ``congrL #[α, β, R, mkBind a m, fn.beta #[c.val], b, ← mkCongrArg fn c.prf]
    unless m.isAppOf ``ite || m.isAppOf ``loop || (← discr? m).isSome do
      if let some f ← ctx.find m false then return ← go ``knownL #[α, β, γ, R, m, f.val, k, b, f.prf]
      let (x, g) ← introD (← rule g ``bindL #[α, β, γ, R, m, k, b])[0]!
      let (h, g) ← g.intro1
      return some (ctx.add ⟨← red m, x, mkFVar h⟩, g)
    stuck := some (γ, m, k)
  else unless isOk a do return ← go ``tailL #[α, β, R, a, b]
  let a := if let some (_, m, _) := stuck then mkBind a m else a
  -- Then the right side, using what the left side has shown.
  let some (δ, n, l) := bind? b | do
    if b.isAppOf ``Result.fail && stuck.isNone then throwError "the second translation fails"
    unless isOk b || b.isAppOf ``Result.fail do return ← go ``tailR #[α, β, R, a, b]
    if let some (γ, m, k) := stuck then left ctx g α β R γ m k b; return none
    leaf ctx (← rule g ``ret #[α, β, R, a.appArg!, b.appArg!])[0]!; return none
  let n ← nf n
  if isOk n then return ← go ``bindR #[α, β, δ, R, n, ← red n.appArg!, l, a, ← mkEqRefl n]
  if let some (δ', n', f) := bind? n then return ← go ``assocR #[α, β, δ', δ, R, n', f, l, a]
  let b := mkBind b n
  if n.isAppOf ``ite then
    let #[_, c, i, x, y] := n.getAppArgs | throwError "ite"
    if let some (p, h) ← ctx.decide c then return ← go (if p then ``posR else ``negR) #[α, β, δ, R, c, i, x, y, l, a, h]
  else if let some d ← discr? n then
    if let some c ← ctx.ctors.findM? (same ·.lhs d) then
      let fn ← withLocalDeclD `z (← inferType d) fun z => mkLambdaFVars #[z] (b.replace fun e => if e == d then some z else none)
      return ← go ``congrR #[α, β, R, a, b, fn.beta #[c.val], ← mkCongrArg fn c.prf]
  else if !n.isAppOf ``loop then
    if let some f ← ctx.find n then return ← go ``bindR #[α, β, δ, R, n, f.val, l, a, f.prf]
  -- Both wait.
  let g ← g.replaceTargetDefEq (mkAppN (mkConst ``Ref) #[α, β, R, a, b])
  if let some (γ, m, k) := stuck then
    if m.isAppOf ``loop && n.isAppOf ``loop then
      if let some g ← meet ctx g #[α, β, R] γ δ m n k l (loopM ctx) then
        loopM ctx (← rule g ``inline #[α, β, γ, δ, R, m, n, k, l])[0]!
      return none
    unless m.isAppOf ``loop do
      let both ← if m.isAppOf ``ite then pure (n.isAppOf ``ite) <&&> (do same (← atom (m.getArg! 1)).1 (← atom (n.getArg! 1)).1)
        else pure (← discr? n).isSome
      if both && !k.isAppOfArity ``Result.ok 1 then
        if (← meet ctx g #[α, β, R] γ δ m n k l (run ctx)).isNone then return none
      left ctx g α β R γ m k b; return none
  if n.isAppOf ``ite then
    let gs ← rule g ``Second.split #[α, β, R, n.getArg! 1, a, b]
    for (g, p) in gs.zip #[true, false] do
      let (h, g) ← g.intro1
      run (← g.withContext (ctx.assume (n.getArg! 1) p (mkFVar h))) g
    return none
  if let some d ← discr? n then cases ctx g d; return none
  throwError "Aeneas's translation has no step{indentExpr (← red n)}\nwhere it has{indentExpr (if let some (_, m, _) := stuck then m else a)}"

partial def left (ctx : Ctx) (g : MVarId) (α β R γ m k b : Expr) : M Unit := do
  if m.isAppOf ``ite then
    let #[_, c, i, x, y] := m.getAppArgs | throwError "ite"
    if let some (p, h) ← ctx.decide c then
      return ← run ctx (← rule g (if p then ``posL else ``negL) #[α, β, γ, R, c, i, x, y, k, b, h])[0]!
    for (g, p) in (← rule g ``iteL #[α, β, γ, R, c, i, x, y, k, b]).zip #[true, false] do
      let (h, g) ← g.intro1
      run (← g.withContext (ctx.assume c p (mkFVar h))) g
  else if let some d ← discr? m then cases ctx g d
  else throwError "the second translation has no loop here"
end

elab "second" : tactic => Tactic.liftMetaFinishingTactic fun g => do
  let (_, g) ← (← g.replaceTargetDefEq ((← delta? (← g.getType)).getD (← g.getType))).intros
  g.withContext do
  let #[α, a, b] := (← instantiateMVars (← g.getType)).getAppArgs | throwError "second"
  let a ← if isOk a then pure (mkApp a.appFn! ((← delta? a.appArg!).getD a.appArg!)) else pure ((← delta? a).getD a)
  let some b ← delta? b | throwError "second"
  (run {} (← rule g ``agree #[α, a, b])[0]!).run' #[]

end Second
