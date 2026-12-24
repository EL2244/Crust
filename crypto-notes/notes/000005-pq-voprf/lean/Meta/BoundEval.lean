import Meta.BoundAbs
/-! Untrusted. Values of terms without effects, guards and weakening. -/
open Lean Meta Aeneas.Std

namespace Sylvanite.Leak.Bound.An
open Instrument

abbrev Fact := Expr × Expr
abbrev Facts := MetaM (Array Fact)

def lazy {α : Type} (act : MetaM α) : MetaM (MetaM α) := do
  let r ← IO.mkRef (none : Option α)
  return do
    if let some v ← r.get then return v
    let v ← act; r.set (some v); return v

/-- `pf` proves `predAt ty (stripSelf abs) x`. -/
structure Val where
  abs : Abs
  pf : MetaM Expr
instance : Inhabited Val := ⟨⟨.top, pure default⟩⟩
def Val.top : Val := ⟨.top, pure (mkConst ``True.intro)⟩

structure Ctx where
  env : PersistentHashMap Expr Val := {}
  facts : Array Fact := #[]
  /-- Bounds on the symbols of a loop state in terms of outer symbols. -/
  sub : List (Expr × Num) := []
  /-- Growing symbol, counter, bound at the start, growth per step, start of the counter. -/
  lower : List (Expr × Expr × Lin × Int × Int) := []
  root : Nat := 0
  dry : Bool := false
  depth : Nat := 0
abbrev M := ReaderT Ctx MetaM

def dummy : Expr := mkConst ``True.intro
def c0 (n : Name) := mkConst n
def mkNatLT (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) (c0 ``Nat) (c0 ``instLTNat) a b

initialize nOmega : IO.Ref Nat ← IO.mkRef 0

def closedLe? (g : Expr) : Option Expr := do
  let (_, a, b) ← g.le?
  let x ← a.nat?; let y ← b.nat?
  if x ≤ y then some (mkApp3 (c0 ``Nat.le_of_ble_eq_true) a b (mkApp2 (mkConst ``Eq.refl [1]) (c0 ``Bool) (c0 ``Bool.true))) else none

def omegaBy (facts : Array Fact) (g : Expr) : MetaM Expr := do
  if let some p := closedLe? g then return p
  if let some (_, a, b) := g.eq? then if a == b then return ← mkEqRefl a
  if let some (_, a, b) := g.le? then if a == b then return mkApp (c0 ``le_refl') a
  if let some f := facts.find? (·.1 == g) then return f.2
  if let some f := facts.find? (·.1.isConstOf ``False) then return ← mkFalseElim g f.2
  nOmega.modify (· + 1)
  let hs := facts.toList.map fun (t, p) => hint p t
  if g.isConstOf ``False then
    let m ← mkFreshExprSyntheticOpaqueMVar g
    Lean.Elab.Tactic.Omega.omega hs m.mvarId!
    return ← instantiateMVars m
  withLocalDeclD `hn (mkNot g) fun hn => do
    let m ← mkFreshExprSyntheticOpaqueMVar (c0 ``False)
    Lean.Elab.Tactic.Omega.omega (hn :: hs) m.mvarId!
    return mkApp2 (c0 ``Classical.byContradiction) g (← mkLambdaFVars #[hn] (← instantiateMVars m))

def atoms (e : Expr) : Array Expr := Id.run do
  let mut r := #[]
  let rec go (e : Expr) (r : Array Expr) : Nat → Array Expr
    | 0 => r
    | n + 1 => if (unleaf e).isSome then (if r.contains e then r else r.push e)
      else if e.isApp then e.getAppArgs.foldl (fun r a => go a r n) r else r
  r := go e r 40
  return r

def inScope (k : Nat) (e : Expr) : MetaM Bool := do
  let l ← getLCtx
  return !e.hasAnyFVar fun f => match l.find? f with | some d => d.index ≥ k | none => true

def scope : MetaM Nat := return (← getLCtx).numIndices

partial def isPath (x : Expr) : Bool := x.isFVar || (x.isProj && isPath x.projExpr!)

def selfify (ty x : Expr) (a : Abs) (all := false) : MetaM Abs := do
  unless isPath x do return a
  let a' ← match ← shape ty with | .num .. | .state | .seq _ _ none => expand ty a | _ => pure a
  norm ty <| ← mapLeaves ty x a' false fun ty t n => do
    unless all || (← small ty) do return n
    let none' (l : Option Lin) := l.isNone
    return if !n.isConst && none' n.slo && none' n.shi then { n with slo := some (.self t), shi := some (.self t) }
      else if !n.isConst && none' n.slo && n.hi < huge then { n with slo := some (.self t) }
      else n

/-- The facts that a value gives about its leaf. -/
def leafFacts (ty x : Expr) (v : Val) : Facts := do
  if v.abs == .bot then return #[(c0 ``False, ← v.pf)]
  let t ← leaf ty x
  let a ← expand ty (← stripSelf ty x v.abs)
  match a, ← shape ty with
  | .num n, sh =>
    let ps := numProps t n (← maxOf ty)
    let mut r ← if ps.isEmpty then pure #[] else do pure (ps.zip (conjAll ps (← v.pf)))
    if let .num k mx := sh then
      if n.hi ≥ mx && !t.isAppOf ``OfNat.ofNat then r := r.push (mkNatLE t (mkNatLit mx), if k.isConstOf ``IScalarTy.I32 then mkApp (c0 ``ioff_le) x else mkApp2 (c0 ``val_le) k x)
    return r
  | .seq _ _, .seq _ e (some n) =>
    let some k := lit? n | return #[]
    return #[(mkNatEq t (mkNatLit k), mkApp3 (c0 ``arr_len) e n x)]
  | .seq l el, .seq vn e none =>
    let (ps, al) ← seqProps ty l el x
    let mut r ← if ps.isEmpty then pure #[] else do pure (ps.zip (conjAll (ps ++ al.toArray) (← v.pf)))
    if l.hi ≥ big then r := r.push (mkNatLE t (mkNatLit big), mkApp2 (c0 (if vn == ``Slice.val then ``slice_le else ``vec_le)) e x)
    return r
  | _, _ => return #[]

def getNum (ty : Expr) (a : Abs) : MetaM Num := do
  match ← expand ty a with
  | .num n => return n
  | .seq l _ => if let .seq _ _ (some _) ← shape ty then topNum ty else return l
  | .bot => return ⟨1, 0, none, none⟩
  | a => throwError "not a number: {a} : {ty}"

def elemOf (ty x : Expr) (v : Val) : MetaM (Abs × MetaM Expr) := do
  let .seq _ et _ ← shape ty | throwError "elemOf {ty}"
  match v.abs with
  | .bot => return (.bot, do mkFalseElim (mkApp3 (c0 ``All) et (← pred et .bot) (← valOf ty x)) (← v.pf))
  | .seq _ e =>
    if e == .top then return (.top, do return mkApp2 (c0 ``All.top) et (← valOf ty x))
    return (e, do
      let .seq l e ← stripSelf ty x v.abs | unreachable!
      let (ps, al) ← seqProps ty l e x
      return (conjAll (ps ++ al.toArray) (← v.pf)).back!)
  | _ => return (.top, do return mkApp2 (c0 ``All.top) et (← valOf ty x))

/-- The values of the fields xs of alternative i. -/
def fieldVals (ty x : Expr) (v : Val) (i : Nat) (xs : Array Expr) : MetaM (Array Val) := do
  let .ind _ _ _ ts _ ← shape ty | throwError "fieldVals {ty}"
  match v.abs with
  | .bot => return xs.map fun _ => v
  | .data cs =>
    let some c := cs[i]! | return xs.map fun _ => ⟨.bot, v.pf⟩
    let all ← lazy do
      let .data cs' ← expand ty (← stripSelf ty x v.abs) | unreachable!
      let c' := cs'[i]!.get!
      let ps ← comps ts[i]!.2 c' xs
      let hs ← if ps.isEmpty then pure #[] else do pure (conjAll ps (hint (← v.pf) (conj ps)))
      let mut j := 0; let mut r := #[]
      for a in c' do
        if a == .top then r := r.push dummy else r := r.push hs[j]!; j := j + 1
      return r
    return c.toArray.mapIdx fun j a => ⟨a, do return (← all)[j]!⟩
  | _ => return xs.map fun _ => Val.top

def safeOf (t : Expr) : Nat := if t.isConstOf ``UScalarTy.Usize then 2 ^ 32 - 1 else
  2 ^ ((t.constName!.getString!.drop 1).toNat?.getD 64) - 1

def lemmas (ns f : Name) : MetaM (Array Name) := do
  let b := `Sylvanite.Leak.Bound ++ ns ++ f.replacePrefix `Aeneas.Std .anonymous
  let env ← getEnv
  return (#[b ++ `ix, b] ++ #[`u, `int, `usize, `range, `rangeTo, `rangeFrom, `deref_mut, `to_slice_mut].map (b ++ ·)).filter env.contains

def openLemma (n : Name) : MetaM (Array (Name × Expr) × Expr) := do
  let mut ty := (← getConstInfo n).type
  let mut xs := #[]
  while ty.isForall do
    let m ← mkFreshExprMVar ty.bindingDomain!
    xs := xs.push (ty.bindingName!, m)
    ty := ty.bindingBody!.instantiate1 m
  return (xs, ty)

partial def splitAnd (t h : Expr) : Array Fact :=
  match t.and? with
  | some (a, b) => splitAnd a (mkApp3 (c0 ``And.left) a b h) ++ splitAnd b (mkApp3 (c0 ``And.right) a b h)
  | none => if t.isConstOf ``True then #[] else #[(t, h)]

def isNatFact (t : Expr) : Bool :=
  match t.le?, t.eq? with
  | some (ty, _, _), _ => ty.isConstOf ``Nat
  | _, some (ty, _, _) => ty.isConstOf ``Nat
  | _, _ => false

initialize keep : IO.Ref Bool ← IO.mkRef false

mutual
partial def symNum (s : Expr) : M Num := do
  if s.isFVar then return ⟨0, big, some (.self s), some (.self s)⟩
  let some x := unleaf s | throwError "symbol {s}"
  getNum (← inferType x) (← absOf x).abs

partial def evalHi (l : Lin) : M Int :=
  l.ts.foldlM (init := l.c) fun r (s, k) => do let n ← symNum s; return r + k * (if k > 0 then n.hi else n.lo)
partial def evalLo (l : Lin) : M Int :=
  l.ts.foldlM (init := l.c) fun r (s, k) => do let n ← symNum s; return r + k * (if k > 0 then n.lo else n.hi)

partial def tighten (n : Num) (mx : Nat) : M Num := do
  let ok (l : Option Lin) := l.filter (·.ts.length ≤ 5)
  let n := { n with slo := ok n.slo, shi := ok n.shi }
  let hi ← match n.shi with | some l => do pure (min n.hi (← evalHi l).toNat) | none => pure n.hi
  let lo ← match n.slo with | some l => do pure (max n.lo (← evalLo l).toNat) | none => pure n.lo
  let ne (l : Option Lin) := l.filter (!·.ts.isEmpty)
  return ⟨lo, min hi mx, ne n.slo, ne n.shi⟩

/-- Proves a goal from the facts, the path and what is known of the leaves that they mention. -/
partial def prove (g : Expr) (fs : Array Fact) : M Expr := do
  if let some p := closedLe? g then return p
  if let some f := fs.find? (·.1 == g) then return f.2
  let mut fs := fs ++ (← read).facts
  let mut seen := #[]
  let mut todo := fs.foldl (fun r f => r ++ atoms f.1) (atoms g)
  for _ in [0:3] do
    let mut next := #[]
    for s in todo do
      if seen.contains s then continue
      seen := seen.push s
      let x := (unleaf s).get!
      if let some v := (← read).env.find? x <|> (if x.isProj then some default else none) then
        let v ← if (← read).env.contains x then pure v else absOf x
        let new ← leafFacts (← inferType x) x v
        for f in new do
          unless fs.any (·.1 == f.1) do fs := fs.push f; next := next ++ atoms f.1
      else
        let new ← leafFacts (← inferType x) x Val.top
        fs := fs ++ new
    todo := next
  try omegaBy fs g catch ex => throwError "cannot prove {g}\nfrom {fs.map (·.1)}\n{ex.toMessageData}"

partial def provable (g : Expr) (fs : Array Fact) : M Bool := do
  try discard (prove g fs); return true catch _ => return false

/-- A value for the leaf of x from a bound and the facts that imply it. -/
partial def numVal (ty x : Expr) (n : Num) (fs : Facts) (el : Abs := .top) (pel : MetaM Expr := pure dummy) : M Val := do
  let mx ← maxOf ty
  let n ← tighten n mx
  if n.lo > n.hi then
    let ctx ← read
    return ⟨.bot, ← lazy do prove (c0 ``False) (← fs) { ctx with env := ctx.env.erase x }⟩
  let isSeq := (← shape ty) matches .seq ..
  let a ← norm ty (if isSeq then .seq n el else .num n)
  let ctx ← read
  return ⟨a, ← lazy do
    let a ← expand ty (← stripSelf ty x a)
    let t ← leaf ty x
    let (ps, al) ← match a with
      | .seq l e => seqProps ty l e x
      | .num n => pure (numProps t n mx, none)
      | _ => unreachable!
    let fs ← if ps.isEmpty then pure #[] else fs
    let hs ← ps.mapM fun p => prove p fs { ctx with env := ctx.env.erase x }
    return conjMk (ps ++ al.toArray) (hs ++ (← if al.isSome then (#[·]) <$> pel else pure #[]))⟩

partial def bounds (e : Expr) (n : Num) (fs : Facts) : M (MetaM (Expr × Expr)) := do
  let ctx ← read
  return do
    let fs ← fs
    return (← prove (mkNatLE (mkNatLit n.lo) e) fs ctx, ← prove (mkNatLE e (mkNatLit n.hi)) fs ctx)

partial def eqc (e : Expr) (n : Num) (fs : Facts) : M (MetaM Expr) := do
  let ctx ← read
  return do prove (mkNatEq e (mkNatLit n.lo)) (← fs) ctx

partial def evalNat (e : Expr) : M (Num × Facts) := do
  if let some k := e.nat? then return (.const k, pure #[])
  if e.isFVar then return (← symNum e, pure #[])
  if let some x := unleaf e then
    let ty ← inferType x
    let v ← absOf x
    return (← getNum ty v.abs, leafFacts ty x v)
  let a := e.getAppArgs
  let f := e.getAppFn.constName?.getD .anonymous
  if f == ``safeMax then
    let k := safeOf (← whnfD a[0]!)
    return (.const k, return #[(mkNatEq e (mkNatLit k), ← mkEqRefl e)])
  if f == ``Nat.div || f == ``Nat.mul || f == ``Nat.add then
    if let some k ← evalNatLit? e then return (.const k, return #[(mkNatEq e (mkNatLit k), ← mkEqRefl e)])
  unless a.size == 6 do throwError "evalNat {e}"
  let x := a[4]!; let y := a[5]!
  let (n, fn) ← evalNat x; let (m, fm) ← evalNat y
  let both : Facts := return (← fn) ++ (← fm)
  let mx := 2 ^ 300
  let lin (p q : Option Lin) (r : Lin) := if p.isNone && q.isNone then none else some r
  let okUp (n : Num) := n.shi.isSome || n.hi < huge
  let fact (extra : MetaM Expr) : Facts := do
    let h ← extra
    return (← both) ++ splitAnd (← instantiateMVars (← inferType h)).headBeta h
  if f == ``HAdd.hAdd then
    return (← tighten ⟨n.lo + m.lo, n.hi + m.hi, lin n.slo m.slo (n.down.add m.down),
      if okUp n && okUp m then lin n.shi m.shi (n.up.add m.up) else none⟩ mx, both)
  if f == ``HSub.hSub then
    -- The linear upper bound holds only if it is not negative; the callers know y ≤ x.
    let r ← tighten ⟨n.lo - m.hi, n.hi - m.lo, if okUp m then lin n.slo m.shi (n.down.sub m.up) else none,
      if okUp n then lin n.shi m.slo (n.up.sub m.down) else none⟩ mx
    return (r, both)
  if f == ``HMul.hMul then
    if m.isConst then
      let p ← eqc y m fm
      return (⟨n.lo * m.lo, n.hi * m.lo, n.slo.map (·.smul m.lo), n.shi.map (·.smul m.lo)⟩,
        if y.nat?.isSome then both else fact do return mkApp4 (c0 ``mul_c) x y (mkNatLit m.lo) (← p))
    if n.isConst then
      let p ← eqc x n fn
      return (⟨n.lo * m.lo, n.lo * m.hi, m.slo.map (·.smul n.lo), m.shi.map (·.smul n.lo)⟩,
        if x.nat?.isSome then both else fact do return mkApp4 (c0 ``c_mul) x y (mkNatLit n.lo) (← p))
    if n.hi ≥ m.hi then
      let p ← bounds y m fm
      return (⟨n.lo * m.lo, n.hi * m.hi, n.slo.map (·.smul m.lo), n.shi.map (·.smul m.hi)⟩,
        fact do let (l, h) ← p; return mkAppN (c0 ``mul_in) #[x, y, mkNatLit m.lo, mkNatLit m.hi, l, h])
    let p ← bounds x n fn
    return (⟨n.lo * m.lo, n.hi * m.hi, m.slo.map (·.smul n.lo), m.shi.map (·.smul n.hi)⟩,
      fact do let (l, h) ← p; return mkAppN (c0 ``in_mul) #[x, mkNatLit n.lo, mkNatLit n.hi, y, l, h])
  if f == ``HDiv.hDiv then
    let up := if n.hi ≥ huge then n.shi else none
    if m.isConst then
      let p ← eqc y m fm
      let k : Int := m.lo
      let exact := match n.slo, n.shi with
        | some a, some b => if a == b && k > 0 && a.c % k == 0 && a.ts.all (·.2 % k == 0) then
            some (⟨a.ts.map fun (s, c) => (s, c / k), a.c / k⟩ : Lin) else none
        | _, _ => none
      let q ← bounds x n fn
      let f1 : Facts := if y.nat?.isSome then both else fact do return mkApp4 (c0 ``div_c) x y (mkNatLit m.lo) (← p)
      return (⟨n.lo / m.lo, n.hi / m.lo, exact, exact <|> up⟩, if n.hi ≥ huge then f1 else do
        let (l, h) ← q
        let h := mkAppN (c0 ``div_bd) #[x, y, mkNatLit m.lo, mkNatLit n.lo, mkNatLit n.hi, ← p, l, h]
        return (← f1) ++ splitAnd (mkAnd (mkNatLE (mkNatLit (n.lo / m.lo)) e) (mkNatLE e (mkNatLit (n.hi / m.lo)))) h)
    if m.lo == 0 then return (⟨0, n.hi, none, up⟩, fact do return mkApp2 (c0 ``Nat.div_le_self) x y)
    let p ← bounds y m fm
    return (⟨n.lo / m.hi, n.hi / m.lo, none, up⟩, fact do
      let (l, h) ← p
      return mkAppN (c0 ``div_in) #[x, y, mkNatLit m.lo, mkNatLit m.hi, ← omegaBy #[] (mkNatLE (mkNatLit 1) (mkNatLit m.lo)), l, h])
  if f == ``HMod.hMod then
    if m.isConst && m.lo > 0 then
      let p ← eqc y m fm
      if n.hi < m.lo then
        let ctx ← read
        return (n, fact do return hint (mkApp3 (c0 ``Nat.mod_eq_of_lt) x y (← prove (mkNatLT x y) (← both) ctx)) (mkNatEq e x))
      let r : Num := if n.isConst then .const (n.lo % m.lo) else ⟨0, m.lo - 1, none, none⟩
      return (r, if y.nat?.isSome then both else fact do return mkApp4 (c0 ``mod_c) x y (mkNatLit m.lo) (← p))
    return (⟨0, n.hi, none, none⟩, fact do return mkApp2 (c0 ``Nat.mod_le) x y)
  -- Powers come from shifts, so the base is taken to be 2; the kernel rejects the proof for any other.
  if f == ``HPow.hPow then
    if m.isConst then
      let p ← eqc y m fm
      return (.const (2 ^ m.lo), fact do return hint (mkApp3 (c0 ``pow_c) y (mkNatLit m.lo) (← p)) (mkNatEq e (mkNatLit (2 ^ m.lo))))
    if m.hi > 256 then throwError "shift by {y} : {m}"
    let p ← bounds y m fm
    return (⟨2 ^ m.lo, 2 ^ m.hi, none, none⟩, fact do
      let (l, h) ← p
      return hint (mkAppN (c0 ``pow_in) #[y, mkNatLit m.lo, mkNatLit m.hi, l, h])
        (mkAnd (mkNatLE (mkNatLit (2 ^ m.lo)) e) (mkNatLE e (mkNatLit (2 ^ m.hi)))))
  if n.isConst && m.isConst && [``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor].contains f then
    let k := if f == ``HAnd.hAnd then n.lo &&& m.lo else if f == ``HOr.hOr then n.lo ||| m.lo else n.lo ^^^ m.lo
    let p ← eqc x n fn; let q ← eqc y m fm
    return (.const k, do return #[(mkNatEq e (mkNatLit k),
      mkAppN (c0 ``bin_c) #[e.appFn!.appFn!, x, y, mkNatLit n.lo, mkNatLit m.lo, ← p, ← q])])
  if f == ``HAnd.hAnd then return (⟨0, min n.hi m.hi, none, none⟩, fact do return mkApp2 (c0 ``and_le) x y)
  if f == ``HOr.hOr then return (⟨0, n.hi + m.hi, none, none⟩, fact do return mkApp2 (c0 ``or_le) x y)
  if f == ``HXor.hXor then return (⟨0, n.hi + m.hi, none, none⟩, fact do return mkApp2 (c0 ``xor_le) x y)
  throwError "evalNat {e}"

partial def evalNatLit? (e : Expr) : M (Option Nat) := do
  if e.hasFVar then return none
  let v ← whnfD e
  return v.rawNatLit? <|> v.nat?

/-- The value of x from the conjuncts of a lemma; the second component of `R` is the abstract value of its R. -/
partial def fromPost (ty x : Expr) (cs : Array Fact) (R : Option (Expr × Abs)) : M Val := do
  for (t, h) in cs do
    if let some (R, a) := R then
      if t.isApp && t.appArg! == x && t.appFn! == R then return ⟨a, pure h⟩
    if let some (_, l, r) := t.eq? then
      if l == x then return ← transport ty x r h
    if ← (pure (t.isAppOfArity ``Bound.Back 8) <&&> do return (← canon t.appArg!) == x) then
      let a := t.getAppArgs
      let el := if a[3]!.isLambda && a[3]!.bindingBody!.isConstOf ``False then .bot else (R.map (·.2)).getD .top
      return ⟨.back a[0]! a[3]! a[4]! a[5]! a[6]! el, pure h⟩
  if let some (t, h) := cs.find? fun c => c.1.isAppOfArity ``OptP 3 && c.1.appArg! == x then
    let et := t.getAppArgs[0]!; let P := t.getAppArgs[1]!
    let inner {γ} (y : Expr) (k : Expr → Val → M γ) : M γ := do
      let c ← canon (P.beta #[y])
      withLocalDeclD `h c fun g => do k g (← fromPost et y (splitAnd c g) R)
    let a ← withLocalDeclD `y et fun y => inner y fun _ v => return v.abs.strip
    let b ← norm ty (.data [some [], some [a]])
    let ctx ← read
    return ⟨b, ← lazy do
      let Q ← pred ty b
      let motive ← withLocalDeclD `z ty fun z => do mkLambdaFVars #[z] (← mkArrow (mkApp t.appFn! z) (Q.beta #[z]))
      let p ← cases ty 0 motive x fun i ys _ =>
        if i == 0 then pure (mkLambda `h .default (c0 ``True) dummy)
        else inner ys[0]! (fun g v => do mkLambdaFVars #[g] (← coerce et ys[0]! v a)) ctx
      return mkApp p h⟩
  match ← shape ty with
  | .ind _ _ _ ts true =>
    let xs ← fields ty x
    let vs ← (xs.zip ts[0]!.2).mapM fun (y, t) => fromPost t y cs R
    mkData ty 0 xs vs
  | .num .. | .state | .seq .. =>
    let t ← leaf ty x
    let mut n ← topNum ty
    let mut fs : Facts := pure (cs.filter (isNatFact ·.1))
    for (c, h) in cs do
      let mut c := c
      if c.isArrow then
        let some (_, a, b) := c.bindingDomain!.le? | continue
        let some (na, fa) ← (try some <$> evalNat a catch _ => pure none) | continue
        let (nb, fb) ← evalNat b
        unless na.hi ≤ nb.lo do continue
        let ctx ← read; let old := fs; let c' := c
        fs := do return (← old).push (c'.bindingBody!, mkApp h (← prove c'.bindingDomain! ((← fa) ++ (← fb)) ctx))
        c := c.bindingBody!
      let old := fs
      if let some (_, l, r) := c.eq? then
        if l == t then
          let some (m, fm) ← (try some <$> evalNat r catch _ => pure none) | continue
          n := { m with lo := max n.lo m.lo, hi := min n.hi m.hi }; fs := return (← old) ++ (← fm)
      else if let some (_, l, r) := c.le? then
        let l1 := l.isAppOfArity ``HAdd.hAdd 6 && l.appFn!.appArg! == t
        if l == t || l1 then
          let some (m, fm) ← (try some <$> evalNat r catch _ => pure none) | continue
          let hi := m.hi - (if l1 then 1 else 0)
          n := { n with hi := min n.hi hi, shi := n.shi <|> (if l1 || (m.hi < huge && !t.isAppOf ``HB.sz) then none else m.shi) }
          fs := return (← old) ++ (← fm)
    let mut el := Abs.top; let mut pel : MetaM Expr := pure dummy
    if let (.seq .., some (_, a)) := (← shape ty, R) then
      for (c, h) in cs do
        if c.isAppOfArity ``All 3 && c.appArg!.appArg! == x then el := a; pel := pure h
    numVal ty x n fs el pel
  | _ => return Val.top

/-- The value of x from h : x = r. -/
partial def transport (ty x r h : Expr) : M Val := do
  let v ← absOf r
  if v.abs == .top then return v
  let ctx ← read
  return ⟨v.abs, ← lazy do
    let P ← pred ty v.abs
    return mkAppN (mkConst ``Eq.mpr [0]) #[P.beta #[x], P.beta #[r], ← mkCongrArg P h, ← coerce ty r v v.abs ctx]⟩

partial def mkData (ty : Expr) (i : Nat) (xs : Array Expr) (vs : Array Val) : M Val := do
  let .ind _ _ _ ts _ ← shape ty | throwError "mkData {ty}"
  if let some v := vs.find? (·.abs == .bot) then return v
  let a ← norm ty (.data (ts.toList.mapIdx fun j _ => if j == i then some (vs.toList.map (·.abs)) else none))
  return ⟨a, ← lazy do
    let r ← (vs.zip (xs.zip ts[i]!.2)).filterMapM fun (v, x, t) => do
      let a ← norm t (← stripSelf t x v.abs)
      if a == .top then return none else return some (← predAt t a x, ← v.pf)
    return conjMk (r.map (·.1)) (r.map (·.2))⟩

/-- For an opened lemma with a predicate `R`: chooses `R` to cover its hypotheses `R x` and `All R xs`, and returns it
with the action that proves them. -/
partial def discharge (xs : Array (Name × Expr)) : M (Option (Expr × Abs) × MetaM Unit) := do
  let some (_, R) := xs.find? (·.1 == `R) | return (none, pure ())
  let α := (← whnfCore (← instantiateMVars (← inferType R))).bindingDomain!
  let mut hs := #[]; let mut a := Abs.bot
  for (_, m) in xs do
    if (← m.mvarId!.isAssigned) || m == R then continue
    let ty ← instantiateMVars (← inferType m)
    let isAll := ty.isAppOfArity ``All 3
    unless isAll || ty.getAppFn == R do continue
    let x ← canon (if isAll then ty.appArg!.appArg! else ty.appArg!)
    let t ← inferType x
    if ← tracked α then
      let v ← absOf x
      a ← join α a (← if isAll then (·.1) <$> elemOf t x v else kept v.abs)
      hs := hs.push (m, isAll, t, x, v)
    else a := .top; hs := hs.push (m, isAll, t, x, Val.top)
  a ← norm α a
  let P := mkApp2 (c0 ``Hole) α (← pred α a)
  R.mvarId!.assign P
  let ctx ← read
  return (some (P, a), for (m, isAll, t, x, v) in hs do
    m.mvarId!.assign (← if ctx.dry then pure dummy else if isAll then coerceAll t x v a ctx else coerce t x v a ctx))

/-- After `bound_keep`, an element without a numeric bound keeps one in the symbols of the statement. -/
partial def kept (a : Abs) : M Abs := do
  unless (← keep.get) && (← read).depth == 0 do return a.strip
  a.mapNum fun n => do
    if n.hi < huge then return n.strip
    return { n.strip with shi := (← n.shi.mapM (elimLin · true (← read).root)).filter (·.c < huge) }

partial def absOf (x : Expr) : M Val := do
  if let some v := (← read).env.find? x then return v
  let ty ← inferType x
  if x.isFVar then return ⟨← selfify ty x .top, pure dummy⟩
  if x.isProj then
    let s := x.projExpr!; let sty ← inferType s
    let v := (← fieldVals sty s (← absOf s) 0 (← fields sty s))[x.projIdx!]!
    return ⟨← selfify ty x v.abs, v.pf⟩
  let sh ← shape ty
  if x.isConstOf ``Bool.true || x.isConstOf ``Bool.false then return ⟨.bool (x.isConstOf ``Bool.true), mkEqRefl x⟩
  if let (some (c, xs), .ind ..) := (← ctor? x, sh) then return ← mkData ty c.cidx xs (← xs.mapM absOf)
  if let (true, .seq _ et _) := (x.isAppOf `sylvanite_reduce.trie.Trie.Empty, sh) then
    return ← numVal ty x (← topNum ty) (pure #[]) .bot do return mkApp2 (c0 ``All.nil) et (← pred et .bot)
  if let .num .. := sh then
    let t ← leaf ty x
    if let some k := t.nat? then return ⟨.num (.const k), mkEqRefl t⟩
    if t.isAppOf ``List.length then
      let (n, fs) ← evalNat t
      return ← numVal ty x n fs
  if x.isConst then
    if let some v := (← getConstInfo x.constName!).value? then return ← absOf (← canon v)
  if x.isAppOfArity ``core.mem.replace 3 then return ← absOf (← mkAppM ``Prod.mk #[x.appFn!.appArg!, x.appArg!])
  if x.isAppOfArity ``Decidable.decide 2 then
    let p := x.appFn!.appArg!
    let some (b, h) ← decideProp p | return Val.top
    return ⟨.bool b, do return mkApp3 (c0 (if b then ``dec_true else ``dec_false)) p x.appArg! (← h)⟩
  if x.isApp && (x.appFn!.isFVar || x.appFn!.isProj) then
    let vb ← absOf x.appFn!
    let .back α R F _ len el := vb.abs | return Val.top
    let y := x.appArg!; let yt ← inferType y
    let ctx ← read
    let parts ← if F.isAppOf ``FS2 then fields yt y else pure #[y]
    let vs ← parts.mapM absOf
    let mut S := el
    if ← tracked α then
      for p in parts, v in vs do
        S ← join α S (← if F.isAppOf ``FId then pure v.abs.strip else do (·.1) <$> elemOf (← inferType p) p v)
    else S := .top
    let S' ← norm α S
    let h ← lazy do
      let PS ← pred α S'
      let le ← withLocalDeclD `a α fun a => withLocalDeclD `h (R.beta #[a]) fun h => do
        mkLambdaFVars #[a, h] (← coerce α a ⟨el, pure h⟩ S' ctx)
      let hs ← (parts.zip vs).mapM fun (p, v) => do
        if F.isAppOf ``FId then coerce yt p v S' ctx else coerceAll (← inferType p) p v S' ctx
      let hy ← if hs.size == 2 then mkAppM ``And.intro hs else pure hs[0]!
      return mkAppN (← vb.pf) #[PS, le, y, hy]
    let l ← canon (len.beta #[y])
    let (n, fn) ← evalNat l
    let t ← leaf ty x
    return ← numVal ty x n (do return (← fn).push (mkNatEq t l, .proj ``And 1 (← h))) S' (do return .proj ``And 0 (← h))
  if x.isAppOfArity ``Aeneas.Std.Array.make 4 then
    let .seq _ et _ := sh | unreachable!
    unless ← tracked et do return Val.top
    let some (_, es) := x.getAppArgs[2]!.listLit? | return Val.top
    let es ← es.mapM fun e => do let e ← canon e; return (e, ← absOf e)
    let a ← norm et (← es.foldlM (fun a e => join et a e.2.abs.strip) .bot)
    let ctx ← read
    return ← numVal ty x (← topNum ty) (pure #[]) a do
      let P ← pred et a
      let mut l := mkApp (mkConst ``List.nil [0]) et
      let mut h := mkApp2 (c0 ``All.nil) et P
      for (e, v) in es.reverse do
        h := mkAppN (c0 ``All.cons) #[et, P, e, l, ← coerce et e v a ctx, h]
        l := mkApp3 (mkConst ``List.cons [0]) et e l
      return mkAppN (c0 ``make_all) #[et, P, x.getAppArgs[1]!, x.getAppArgs[2]!, x.appArg!, h]
  if let .const n _ := x.getAppFn then
    if (sh matches .num .. | .seq ..) then
      for lem in ← lemmas `PV n do
        let (xs, c) ← openLemma lem
        let some pat := c.find? (·.isAppOf n) | continue
        let some pat := c.find? (fun e => e.isAppOf n && e.getAppNumArgs == x.getAppNumArgs) <|> some pat | continue
        unless ← withReducible (isDefEq pat x) do continue
        let (R, fin) ← discharge xs
        let h ← lazy do fin; instantiateMVars (mkAppN (c0 lem) (xs.map (·.2)))
        let c ← instantiateMVars c
        let c := c.replace fun e => if e.isAppOf n && e.getAppNumArgs == x.getAppNumArgs && e != x then
          (if e.getAppArgs.back? == x.getAppArgs.back? then some x else none) else none
        let c ← canon c
        let v ← withLocalDeclD `h c fun hh => do
          let v ← fromPost ty x (splitAnd c hh) R
          let p ← lazy (withLCtx (← getLCtx) (← getLocalInstances) do mkLambdaFVars #[hh] (← v.pf))
          return (v.abs, p)
        let isNew := n == ``alloc.vec.Vec.new || n == ``alloc.vec.Vec.with_capacity
        if isNew then
          let .seq _ et _ := sh | unreachable!
          let t ← leaf ty x
          return ← numVal ty x (.const 0) (do return #[(mkNatEq t (mkNatLit 0), ← h)]) .bot
            (do return mkApp4 (c0 ``All.ofLen) et (← pred et .bot) (← valOf ty x) (← h))
        return ⟨v.1, do return (← v.2).beta #[hint (← h) c]⟩
  return Val.top

/-- The fact on numbers that a guard gives. -/
partial def natGuard (p : Expr) (pos : Bool) (h : Expr) : M (Option (Nat × Expr × Expr × Fact)) := do
  let a := p.getAppArgs
  let sc (x : Expr) : MetaM Bool := return (← shape (← inferType x)) matches .num ..
  let lf (x : Expr) : MetaM Expr := do let x ← canon x; leaf (← inferType x) x
  let w (t : Expr) := if pos then t else mkNot t
  if let some x := a.back? then
    if let .num t _ ← shape (← inferType (if x.isConstOf ``Bool.true && a[1]!.isApp then a[1]!.appArg! else x)) then
      if t.isConstOf ``IScalarTy.I32 then
        unless p.isAppOfArity ``LT.lt 4 do return none
        let x ← lf a[2]!; let y ← lf a[3]!
        let h := mkApp3 (c0 (if pos then ``ioff_lt else ``ioff_nlt)) a[2]! a[3]! h
        return some (if pos then (0, x, y, mkNatLT x y, h) else (1, y, x, mkNot (mkNatLT x y), h))
  if p.isAppOfArity ``Not 1 && pos then return ← natGuard a[0]! false h
  for (n, lt, sw) in [(``LT.lt, true, false), (``LE.le, false, false), (``GT.gt, true, true), (``GE.ge, false, true)] do
    if p.isAppOfArity n 4 then
      unless ← sc a[2]! do return none
      let x ← lf a[if sw then 3 else 2]!; let y ← lf a[if sw then 2 else 3]!
      let t := w (if lt then mkNatLT x y else mkNatLE x y)
      -- 0: x < y, 1: x ≤ y
      return some (if pos then (if lt then 0 else 1, x, y, t, h) else (if lt then 1 else 0, y, x, t, h))
  if p.isAppOfArity ``Eq 3 then
    if ← sc a[1]! then
      let .num t _ ← shape a[0]! | unreachable!
      let x ← lf a[1]!; let y ← lf a[2]!
      return some (if pos then 2 else 3, x, y, w (mkNatEq x y), mkApp4 (c0 (if pos then ``eq_val else ``ne_val)) t a[1]! a[2]! h)
    if a[1]!.isAppOfArity ``bne 4 && a[2]!.isConstOf ``Bool.true then
      let b := a[1]!.getAppArgs
      let .num t _ ← shape b[0]! | return none
      let x ← lf b[2]!; let y ← lf b[3]!
      return some (if pos then 3 else 2, x, y, (if pos then mkNot else id) (mkNatEq x y),
        mkApp4 (c0 (if pos then ``bne_val else ``nbne_val)) t b[2]! b[3]! h)
  return none

partial def below (n m : Num) (d : Int) : M Bool := do
  if (n.hi : Int) + d ≤ m.lo then return true
  if n.shi.isNone && m.slo.isNone then return false
  return (← evalHi (n.up.sub m.down)) + d ≤ 0

/-- Whether the guard, with this sign, cannot hold; then a proof of False from it. -/
partial def refute (p : Expr) (pos : Bool) (h : Expr) : M (Option (MetaM Expr)) := do
  if p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true && !p.appFn!.appArg!.isAppOf ``bne then
    let b := p.appFn!.appArg!
    let v ← absOf (← canon b)
    let .bool k := v.abs | return none
    if k == pos then return none
    return some do return mkApp3 (c0 (if pos then ``bool_absurd else ``bool_absurd')) b h (← v.pf)
  let some (k, x, y, f) ← natGuard p pos h | return none
  let (n, fn) ← evalNat x; let (m, fm) ← evalNat y
  let dead ← match k with
    | 0 => below m n 0
    | 1 => below m n 1
    | 2 => below m n 1 <||> below n m 1
    | _ => pure (n.isConst && m.isConst && n.lo == m.lo)
  unless dead do return none
  let ctx ← read
  return some do prove (c0 ``False) (((← fn) ++ (← fm)).push f) ctx

partial def decideProp (p : Expr) : M (Option (Bool × MetaM Expr)) := do
  for b in [true, false] do
    let r ← withLocalDeclD `h (if b then mkNot p else p) fun h => do
      let some k ← refute p (!b) h | return none
      return some (← lazy (withLCtx (← getLCtx) (← getLocalInstances) do mkLambdaFVars #[h] (← k)))
    if let some k := r then
      return some (b, do if b then return mkApp2 (c0 ``Classical.byContradiction) p (← k) else k)
  return none

partial def coerceAll (ty x : Expr) (v : Val) (a : Abs) : M Expr := do
  let .seq _ et _ ← shape ty | throwError "coerceAll {ty}"
  if a == .top then return mkApp2 (c0 ``All.top) et (← valOf ty x)
  let (e, h) ← elemOf ty x v
  if e == a then return ← h
  let R ← pred et e
  let f ← withLocalDeclD `a et fun z => withLocalDeclD `h (R.beta #[z]) fun hz => do
    mkLambdaFVars #[z, hz] (← coerce et z ⟨e, pure hz⟩ a)
  return mkAppN (c0 ``All.mono) #[et, R, ← pred et a, ← valOf ty x, ← h, f]

/-- A proof of `predAt ty a x`. -/
partial def coerce (ty x : Expr) (v : Val) (a : Abs) : M Expr := do
  if a == .top || (← read).dry then return dummy
  if v.abs == .bot then return ← mkFalseElim (← predAt ty a x) (← v.pf)
  if v.abs == a && a.closed then return ← v.pf
  if (← stripSelf ty x v.abs) == a then return ← v.pf
  match a with
  | .num n =>
    let ps := numProps (← leaf ty x) n (← maxOf ty)
    let fs ← leafFacts ty x v
    return conjMk ps (← ps.mapM (prove · fs))
  | .seq l e =>
    let (ps, al) ← seqProps ty l e x
    let fs ← leafFacts ty x v
    return conjMk (ps ++ al.toArray) ((← ps.mapM (prove · fs)) ++ (← if al.isSome then (#[·]) <$> coerceAll ty x v e else pure #[]))
  | .data cs =>
    let .ind _ _ _ ts st ← shape ty | throwError "coerce {ty}"
    let alt (x : Expr) (v : Val) (i : Nat) (xs : Array Expr) : M Expr := do
      let vs ← fieldVals ty x v i xs
      let some c := cs[i]! | do
        if let .data cs' := v.abs then if cs'[i]!.isNone then return ← v.pf
        throwError "coerce: {v.abs} to {a}"
      let hs ← (c.toArray.zip (vs.zip (xs.zip ts[i]!.2))).filterMapM fun (a, v, x, t) =>
        if a == .top then pure none else some <$> coerce t x v a
      return conjMk (← comps ts[i]!.2 c xs) hs
    if st then return ← alt x v 0 (← fields ty x)
    if let some (c, xs) ← ctor? x then return ← alt x v c.cidx xs
    let P ← pred ty v.abs; let Q ← pred ty a
    let motive ← withLocalDeclD `z ty fun z => do mkLambdaFVars #[z] (← mkArrow (P.beta #[z]) (Q.beta #[z]))
    let ctx ← read
    let p ← cases ty 0 motive x fun i xs y => do
      withLocalDeclD `h (P.beta #[y]) fun h => do mkLambdaFVars #[h] (← alt y ⟨v.abs, pure h⟩ i xs ctx)
    return mkApp p (← v.pf)
  | _ => throwError "coerce {x}: {v.abs} to {a}"
/-- Removes the symbols that are not in scope k. -/
partial def elimLin (l : Lin) (up : Bool) (k : Nat) : M Lin := do
  let mut r : Lin := .const l.c
  for (s, c) in l.ts do
    if ← inScope k s then r := r.add (.smul c (.self s)); continue
    let hi := (c > 0) == up
    let n ← symNum s
    let mut o := ((← read).sub.lookup s).bind fun o => if hi then o.shi else o.slo
    if !hi then
      if let some (_, i, l0, g, i0) := (← read).lower.find? (·.1 == s) then
        let ni ← symNum i
        let d : Int := if g > 0 then (ni.lo : Int) - i0 else (ni.hi : Int) - i0
        o := some (l0.add (.const (g * d)))
    if o.isNone then
      let o' := if hi then n.shi else n.slo
      if o' != some (.self s) then o := o'
    r := r.add (.smul c (← match o with
      | some o2 => elimLin o2 hi k
      | none => pure (.const (if hi then n.hi else n.lo))))
  return r

end

partial def update (x : Expr) (v : Val) : M Ctx := do
  let ctx := { ← read with env := (← read).env.insert x v }
  unless x.isProj do return ctx
  let s := x.projExpr!; let sty ← inferType s
  let xs ← fields sty s
  let vs ← fieldVals sty s (← absOf s) 0 xs
  let w ← mkData sty 0 xs (vs.set! x.projIdx! v)
  update s w ctx

partial def refine (t : Expr) (f : Num → Num) (fs : Facts) : M Ctx := do
  let some x := unleaf t | read
  if x.isAppOfArity ``alloc.vec.Vec.deref 2 then
    let y := x.appArg!
    let t' ← leaf (← inferType y) y
    return ← refine t' f do return (← fs).push (mkNatEq t t', mkApp2 (c0 ``deref_len) x.appFn!.appArg! y)
  unless isPath x do return ← read
  let ty ← inferType x
  if let .seq _ _ (some _) ← shape ty then return ← read
  let v ← absOf x
  let n ← getNum ty v.abs
  let n' := f n
  if n' == n then return ← read
  let all : Facts := return (← fs) ++ (← leafFacts ty x v)
  let w ← if (← shape ty) matches .seq .. then do
      let (e, pe) ← elemOf ty x v
      numVal ty x n' all e pe
    else numVal ty x n' all
  update x w

/-- The context under a guard that may hold. -/
def assume (p : Expr) (pos : Bool) (h : Expr) : M Ctx := do
  if p.isAppOfArity ``Eq 3 && p.appArg!.isConstOf ``Bool.true && p.appFn!.appArg!.isFVar then
    let b := p.appFn!.appArg!
    return ← update b ⟨.bool pos, pure (if pos then h else mkApp2 (c0 ``bool_false) b h)⟩
  let some (k, x, y, f) ← natGuard p pos h | read
  let (n, fn) ← evalNat x; let (m, fm) ← evalNat y
  let fs : Facts := return ((← fn) ++ (← fm)).push f
  let root := (← read).root
  let rooted (o : Num) : MetaM Bool := ((o.shi.map (·.ts)).getD []).allM fun s => inScope root s.1
  let rn ← rooted n; let rm ← rooted m
  let up (o : Num) (d : Nat) (k : Num) : Num :=
    let n' := k
    let hi := min n'.hi (o.hi - d)
    let mine := n'.shi.isNone || n'.shi == some (.self x) || n'.shi == some (.self y)
    let n := n'
    { n with hi, shi := if hi ≥ huge && o.shi.isSome && mine && (if o == m then rm else rn) then o.shi.map (·.add (.const (-d))) else n.shi }
  let down (o : Num) (d : Nat) (n : Num) : Num := { n with lo := max n.lo (o.lo + d) }
  let ne (o n : Num) : Num := if !o.isConst then n else
    if n.lo == o.lo then { n with lo := n.lo + 1 } else if n.hi == o.lo then { n with hi := n.hi - 1 } else n
  let (fx, fy) : (Num → Num) × (Num → Num) := match k with
    | 0 => (up m 1, down n 1) | 1 => (up m 0, down n 0)
    | 2 => (down m 0 ∘ up m 0, down n 0 ∘ up n 0) | _ => (ne m, ne n)
  let ctx ← refine y fy fs (← refine x fx fs)
  return if n.isConst || m.isConst then ctx else { ctx with facts := ctx.facts.push f }

def elimNum (n : Num) (k mx : Nat) : M Num := do
  let u ← n.shi.mapM (elimLin · true k)
  let d ← n.slo.mapM (elimLin · false k)
  tighten { n with slo := d, shi := u.filter (·.c < huge) } mx

def elim (ty : Expr) (a : Abs) (k : Nat) : M Abs := do
  if a.closed then return a
  norm ty (← a.mapNum fun n => elimNum n k (2 ^ 300))

end Sylvanite.Leak.Bound.An
