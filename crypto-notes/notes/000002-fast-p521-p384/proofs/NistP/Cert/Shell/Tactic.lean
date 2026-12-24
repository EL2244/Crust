import Lean
import NistP.Cert.Shell.Facts
/-!
# Tactics that open a word function

* `fn_intro` replaces `f.eval F x` in the goal by the nodes of a valuation `σ` with `hs : Sat F σ _ body`.
* `fn_nat` turns the statements into linear facts about natural numbers (for `omega`), tracks upper bounds,
  and splits the goal at every mask.

The tactics only build proof terms; nothing here is trusted.
-/
namespace NistP.Shell
open Lean Meta Elab Tactic Isa

def natOf (e : Expr) : MetaM Nat := do
  if let some n := e.rawNatLit? then return n
  if let some n := e.nat? then return n
  let e' ← withTransparency .all (whnf e)
  if let some n := e'.rawNatLit? then return n
  if let some n := e'.nat? then return n
  throwError "not a number: {e}"

partial def listOf (e : Expr) : MetaM (List Expr) := do
  let e ← withTransparency .all (whnf e)
  match e.getAppFnArgs with
  | (``List.cons, #[_, h, t]) => return h :: (← listOf t)
  | (``List.nil, _) => return []
  | _ => throwError "not a list: {e}"

def wTy : Expr := mkConst ``W
def lit (n : Nat) : Expr := mkNatLit n
def wLit (v : Nat) : Expr := mkApp2 (mkConst ``BitVec.ofNat) (lit 64) (lit v)
def toNatE (w : Expr) : Expr := mkApp2 (mkConst ``BitVec.toNat) (lit 64) w

def wLit? (e : Expr) : Option Nat :=
  match e.getAppFnArgs with
  | (``BitVec.ofNat, #[_, v]) => v.rawNatLit? <|> v.nat?
  | _ => none

def parseAtom (e : Expr) : MetaM Atom := do
  let e ← whnfR e
  match e.getAppFnArgs with
  | (``Atom.n, #[i]) => return .n (← natOf i)
  | (``Atom.c, #[v]) =>
    match wLit? v with
    | some n => return .c (BitVec.ofNat 64 n)
    | none => return .c (BitVec.ofNat 64 (← natOf (toNatE v)))
  | _ => throwError "not an atom: {e}"

def atomE (σ : Expr) : Atom → Expr
  | .c v => wLit v.toNat
  | .n i => mkApp σ (lit i)

def wList (l : List Expr) : Expr :=
  l.foldr (fun h t => mkApp3 (mkConst ``List.cons [0]) wTy h t) (mkApp (mkConst ``List.nil [0]) wTy)

/-- The normal form of a list of words: a run of consecutive nodes is written with `seg`. -/
def canonList (σ : Expr) (l : List Expr) : Expr := Id.run do
  let idx (e : Expr) : Option Nat := if e.isApp && e.appFn! == σ then e.appArg!.nat? else none
  match l with
  | h :: _ :: _ =>
    if let some i := idx h then
      if (l.zipIdx).all (fun (e, j) => idx e == some (i + j)) then
        return mkApp3 (mkConst ``seg) σ (lit i) (lit l.length)
    return wList l
  | _ => return wList l

def decideProof (p : Expr) : MetaM Expr := do
  let d ← mkDecide p
  mkExpectedTypeHint (mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (← mkEqRefl (mkConst ``true))) p

/-- Rewrites `sub y o k` and `word y o`: by the given `Res` facts, or by evaluation if `y` is an explicit list. -/
def normSub (σ : Expr) (res : Array Expr) (e : Expr) : MetaM Simp.Result := do
  let resT ← res.mapM fun h => do pure (h, ← instantiateMVars (← inferType h))
  let ctx ← Simp.mkContext {} (simpTheorems := {}) (congrTheorems := ← getSimpCongrTheorems)
  let pre : Simp.Simproc := fun e => do
    let fin (e' prf : Expr) : SimpM Simp.Step := do
      let prf ← mkExpectedTypeHint prf (← mkEq e e')
      return .done { expr := e', proof? := some prf }
    match e.getAppFnArgs with
    | (``sub, #[y, o, k]) =>
      if e.hasLooseBVars then return .continue
      let o' ← natOf o; let k' ← natOf k
      for (h, t) in resT do
        let a := t.getAppArgs
        if a[0]! == y then
          let i ← natOf a[2]!
          let le ← decideProof (← mkLE (mkNatAdd o k) a[3]!)
          let prf := mkApp3 (mkAppN (mkConst ``Res.part) (a.push h)) o k le
          return ← fin (canonList σ ((List.range k').map fun j => mkApp σ (lit (i + o' + j)))) prf
      if y.isAppOf ``List.cons || y.isAppOf ``seg then
        let l ← listOf y
        let l ← l.mapM fun w => do
          if w.isApp && w.appFn! == σ then pure (mkApp σ (lit (← natOf w.appArg!))) else pure w
        let e' := canonList σ ((List.range k').map fun j => l.getD (o' + j) (wLit 0))
        return ← fin e' (← mkEqRefl e')
      return .continue
    | (``word, #[y, o]) =>
      if e.hasLooseBVars then return .continue
      let o' ← natOf o
      for (h, t) in resT do
        let a := t.getAppArgs
        if a[0]! == y then
          let i ← natOf a[2]!
          let lt ← decideProof (← mkLt o a[3]!)
          let prf := mkApp2 (mkAppN (mkConst ``Res.one) (a.push h)) o lt
          return ← fin (mkApp σ (lit (i + o'))) prf
      if y.isAppOf ``List.cons || y.isAppOf ``seg then
        let l ← listOf y
        let w := l.getD o' (wLit 0)
        let w ← if w.isApp && w.appFn! == σ then pure (mkApp σ (lit (← natOf w.appArg!))) else pure w
        return ← fin w (← mkEqRefl w)
      return .continue
    | _ => return .continue
  let (r, _) ← Simp.main e ctx (methods := { pre })
  return r

def note (g : MVarId) (n : Name) (ty prf : Expr) : MetaM (Expr × MVarId) := do
  let (fv, g) ← (← g.assert n ty prf).intro1P
  return (mkFVar fv, g)

/-- `fn_intro`: the goal speaks of `F.fn id x` or `f.eval F x`; `h : that = f.eval F x` may be given. -/
elab "fn_intro" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some ev := t.find? (fun e => e.isAppOfArity ``Fn.eval 3 && !e.hasLooseBVars) | throwError "no Fn.eval in the goal"
  let #[F, f, x] := ev.getAppArgs | unreachable!
  let wf ← mkEq (← mkAppM ``wfBody #[← mkAppM ``Fn.nIn #[f], ← mkAppM ``Fn.body #[f]]) (mkConst ``true)
  let wfp ← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) wf
  let ex := mkApp4 (mkConst ``Fn.intro) F f x wfp
  let (h0, g) ← note g `hx (← inferType ex) ex
  replaceMainGoal [g]
  let hx := mkIdent `hx; let σ := mkIdent `σ; let hs := mkIdent `hs
  let hin := mkIdent `hin; let hout := mkIdent `hout
  let _ := h0
  evalTactic (← `(tactic| obtain ⟨$σ, $hs, $hin, $hout, -⟩ := $hx))
  withMainContext do
  let g ← getMainGoal
  let σ := mkFVar (← getFVarId σ); let hs ← getFVarId hs; let hin ← getFVarId hin; let hout ← getFVarId hout
  let fw ← whnfD f
  let #[nIn, body, outs] := fw.getAppArgs | throwError "not a literal function"
  let outs ← (← listOf outs).mapM (fun e => (parseAtom e : MetaM Atom))
  let n ← natOf nIn
  let g ← g.replaceLocalDeclDefEq hs (mkApp4 (mkConst ``Sat) F σ (lit n) body)
  let g ← g.replaceLocalDeclDefEq hin (mkApp4 (mkConst ``Res) x σ (lit 0) (lit n))
  let g ← g.replaceLocalDeclDefEq hout (← mkEq ev (wList (outs.map (atomE σ))))
  g.withContext do
  let r ← g.rewrite (← g.getType) (mkFVar hout)
  let g ← g.replaceTargetEq r.eNew r.eqProof
  let r ← normSub σ #[mkFVar hin] (← instantiateMVars (← g.getType))
  let g ← applySimpResultToTarget g (← g.getType) r
  let g ← g.clear hout
  let g ← g.tryClear hin
  replaceMainGoal [g]

/-! ## Statements one at a time -/

inductive Item where
  | op (i : Nat) (o : Expr) (a b c : Atom) (prf : Expr)
  | cat (i : Nat) (l : List Slice) (prf : Expr)
  | sel (i : Nat) (prf : Expr)
  | app (i : Nat) (f : Nat) (k : Nat) (prf : Expr)

/-- Takes the first statement off `hs`: what it says, and the goal with `hs` for the rest. -/
def pop (g : MVarId) (hs : FVarId) : MetaM (Option (Item × MVarId × FVarId)) := g.withContext do
  let t ← instantiateMVars (← hs.getType)
  let #[F, σ, i, body] := t.getAppArgs | throwError "not Sat: {t}"
  let i' ← natOf i
  let b ← withTransparency .all (whnf body)
  let (``List.cons, #[_, s, r]) := b.getAppFnArgs | return none
  let h := mkFVar hs
  let fin (lem : Expr) (ty : Expr) (w : Nat) (mk : Expr → Item) : MetaM (Option (Item × MVarId × FVarId)) := do
    let rest := mkApp4 (mkConst ``Sat) F σ (lit (i' + w)) r
    let both ← mkExpectedTypeHint lem (mkAnd ty rest)
    let (e, g) ← note g (Name.mkSimple s!"e{i'}") ty (mkApp3 (mkConst ``And.left) ty rest both)
    let (h', g) ← note g `hs rest (mkApp3 (mkConst ``And.right) ty rest both)
    let g ← g.clear hs
    return some (mk e, g, h'.fvarId!)
  let node := mkApp σ (lit i')
  let s ← whnfR s
  match s.getAppFnArgs with
  | (``Stmt.op, #[o, a, b, c]) =>
    let a' ← parseAtom a; let b' ← parseAtom b; let c' ← parseAtom c
    fin (mkAppN (mkConst ``sat_op) #[F, σ, i, o, a, b, c, r, h])
      (← mkEq node (mkApp4 (mkConst ``Op.eval) o (atomE σ a') (atomE σ b') (atomE σ c'))) 1 (.op i' o a' b' c')
  | (``Stmt.cat, #[l]) =>
    let sl ← (← listOf l).mapM fun e => do
      let #[a, lo, len] := (← whnfR e).getAppArgs | throwError "slice"
      pure (⟨← parseAtom a, ← natOf lo, ← natOf len⟩ : Slice)
    fin (mkAppN (mkConst ``sat_cat) #[F, σ, i, l, r, h]) (← mkEq node (mkApp2 (mkConst ``catEval) σ l)) 1 (.cat i' sl)
  | (``Stmt.sel, #[x, alts]) =>
    let lem := mkAppN (mkConst ``sat_sel) #[F, σ, i, x, alts, r, h]
    let alts' ← (← listOf alts).mapM parseAtom
    fin (← mkAppM ``sat_sel' #[lem]) (← mkEq node (mkApp2 (mkConst ``word) (canonList σ (alts'.map (atomE σ)))
      (toNatE (atomE σ (← parseAtom x))))) 1 (.sel i')
  | (``Stmt.app, #[f, args, k]) =>
    let args' ← (← listOf args).mapM parseAtom
    let k' ← natOf k
    let y := mkApp3 (mkConst ``Calls.fn) F (lit (← natOf f)) (wList (args'.map (atomE σ)))
    fin (mkAppN (mkConst ``sat_app) #[F, σ, i, f, args, k, r, h])
      (mkApp4 (mkConst ``Res) y σ (lit i') (lit k')) k' (.app i' (← natOf f) k')
  | (``Stmt.assert, #[a]) =>
    fin (mkAppN (mkConst ``sat_assert) #[F, σ, i, a, r, h]) (mkConst ``True) 0 (.sel i')
  | _ => throwError "statement not handled: {s}"

/-- Proves `p` by `omega` from the given facts. -/
def omegaFrom (facts : List Expr) (p : Expr) : MetaM (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  try
    let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
    g.withContext do
      let some d := (← getLCtx).lastDecl | throwError "no hypothesis"
      Omega.omega (d.toExpr :: facts) g
    return some (← mkAuxTheorem p (← instantiateMVars m) (zetaDelta := true))
  catch _ => return none

/-- Literals evaluated: `toNat` of a constant word and powers of two. -/
def cleanTy (e : Expr) : Expr :=
  e.replace fun e =>
    match e.getAppFnArgs with
    | (``BitVec.toNat, #[_, w]) => (wLit? w).map lit
    | (``HPow.hPow, #[_, _, _, _, b, k]) => do
      let b ← b.nat?; let k ← k.nat? <|> k.rawNatLit?; pure (lit (b ^ k))
    | _ => none

structure Info where
  hi : Nat
  hiP : Expr            -- toNat ≤ hi
  lo : Nat := 0
  loP : Option Expr := none   -- lo ≤ toNat
  tz : Nat := 0         -- a guess of the number of trailing zero bits
  sl : List (Nat × Nat × Nat × Nat) := []   -- position, node, first bit, length: the value as pieces of other nodes
  srcs : List Expr := []    -- bounds of these nodes
  facts : List Expr := []   -- facts that define the node, and those of its arguments
  deriving Inhabited

structure St where
  σ : Expr
  info : Std.HashMap Nat Info := {}
  sums : List (Name × Atom × Atom × Atom × Nat × Expr) := []

def mkNatMod (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HMod.hMod [0, 0, 0]) Nat.mkType Nat.mkType Nat.mkType
    (mkApp2 (mkConst ``instHMod [0]) Nat.mkType (mkConst ``Nat.instMod)) a b

def mkNatDiv' (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HDiv.hDiv [0, 0, 0]) Nat.mkType Nat.mkType Nat.mkType
    (mkApp2 (mkConst ``instHDiv [0]) Nat.mkType (mkConst ``Nat.instDiv)) a b

def two64 : Nat := 2 ^ 64

def tzOf (n : Nat) : Nat := if n = 0 then 64 else Id.run do
  let mut k := 0
  while !n.testBit k do k := k + 1
  return k

def atomInfo (s : St) (a : Atom) : MetaM Info := do
  match a with
  | .c v =>
    let n := v.toNat
    let p ← mkAppM ``Nat.le_refl #[lit n]
    return { hi := n, hiP := p, lo := n, loP := some p, tz := tzOf n }
  | .n i =>
    if let some x := s.info[i]? then return x
    let w := mkApp s.σ (lit i)
    -- an input: look for bounds in the context
    let mut best : Info := { hi := two64 - 1, hiP := ← mkExpectedTypeHint (← mkAppM ``Nat.le_of_lt_succ #[mkApp (mkConst ``W.lt) w]) (← mkLE (toNatE w) (lit (two64 - 1))) }
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      match t.getAppFnArgs with
      | (``LE.le, #[_, _, x, y]) =>
        if x.isAppOf ``BitVec.toNat && x.appArg! == w then
          if let some n := y.nat? then
            if n < best.hi then best := { best with hi := n, hiP := d.toExpr }
        if y.isAppOf ``BitVec.toNat && y.appArg! == w then
          if let some n := x.nat? then
            if n > best.lo then best := { best with lo := n, loP := some d.toExpr }
      | _ => pure ()
    if best.hi == 0 then best := { best with loP := some (mkApp (mkConst ``Nat.zero_le) (toNatE w)) }
    return best

def Info.known (x : Info) : Option Nat := if x.lo == x.hi && x.loP.isSome then some x.hi else none
def Info.bounds (x : Info) : List Expr := x.hiP :: x.loP.toList

def natE (s : St) : Atom → Expr
  | .c v => lit v.toNat
  | .n i => toNatE (mkApp s.σ (lit i))

def isLowMask (n : Nat) : Option Nat := let k := (n + 1).log2; if 2 ^ k == n + 1 then some k else none

/-- A proof that the atom has the value `n`. -/
def valP (s : St) (a : Atom) (x : Info) (n : Nat) : MetaM Expr := do
  match a with
  | .c _ => mkExpectedTypeHint (← mkEqRefl (lit n)) (← mkEq (toNatE (atomE s.σ a)) (lit n))
  | .n _ => mkAppM ``Nat.le_antisymm #[x.hiP, x.loP.get!]

def leP (s : St) (a : Atom) (x : Info) (n : Nat) : MetaM Expr := do
  let ty ← mkLE (toNatE (atomE s.σ a)) (lit n)
  match a with
  | .c _ => decideProof ty
  | .n _ => mkAppM ``Nat.le_trans #[x.hiP, ← decideProof (← mkLE (lit x.hi) (lit n))]

def allFacts : MetaM (List Expr) := do
  let mut r := []
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      let t ← instantiateMVars d.type
      unless t.isAppOf ``Sat || (t.isAppOf ``Eq && !(t.getArg! 0).isConstOf ``Nat) do r := d.toExpr :: r
  return r

/-- Records a fact about node `i` and an upper (and lower) bound that `omega` derives from it. -/
def record (g : MVarId) (s : St) (i : Nat) (prf : Expr) (args : List Info) (hi : Nat) (lo : Nat := 0) (tz : Nat := 0) :
    MetaM (MVarId × St) := g.withContext do
  let ty := cleanTy (← instantiateMVars (← inferType prf))
  let (n, g) ← note g (Name.mkSimple s!"n{i}") ty (← mkExpectedTypeHint prf ty)
  g.withContext do
  let w := mkApp s.σ (lit i)
  let full ← mkExpectedTypeHint (← mkAppM ``Nat.le_of_lt_succ #[mkApp (mkConst ``W.lt) w]) (← mkLE (toNatE w) (lit (two64 - 1)))
  let fs := n :: full :: args.flatMap (·.bounds)
  let hi := min hi (two64 - 1)
  let hiT ← mkLE (toNatE w) (lit hi)
  let hiP ← if hi == two64 - 1 then pure full else
    match ← omegaFrom fs hiT with
    | some p => pure p
    | none => throwError "bound of node {i}: {hiT} from {ty}"
  let (hiP, g) ← note g (Name.mkSimple s!"b{i}") hiT hiP
  g.withContext do
  let mut g := g
  let mut loP := none
  let mut lo := lo
  if lo > 0 || hi == 0 then
    let loT ← mkLE (lit lo) (toNatE w)
    match ← omegaFrom fs loT with
    | some p => let (q, g') ← note g (Name.mkSimple s!"l{i}") loT p; g := g'; loP := some q
    | none => throwError "lower bound of node {i}: {loT} from {ty}"
  let x : Info := { hi, hiP, lo, loP, tz, facts := n :: (args.flatMap (fun a => a.facts.take 6)) }
  return (g, { s with info := s.info.insert i x })

abbrev Pieces := List (Nat × Nat × Nat × Nat)

def bitsOf (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1

def piecesOf (a : Atom) (x : Info) : Option Pieces :=
  match a with
  | .c v => if v.toNat = 0 then some [] else none
  | .n j => if x.known == some 0 then some [] else if x.sl.isEmpty then some [(0, j, 0, bitsOf x.hi)] else some x.sl

/-- Bits `lo .. lo+len-1` of a value given by pieces, moved to position `pos`. -/
def cutPieces (l : Pieces) (lo len pos : Nat) : Pieces :=
  l.filterMap fun (p, j, a, n) =>
    let b := max p lo; let e := min (p + n) (lo + len)
    if b < e then some (b - lo + pos, j, a + (b - p), e - b) else none

def mergePieces (l : Pieces) : Pieces :=
  let l := (l.toArray.qsort (fun a b => a.1 < b.1)).toList
  (l.foldl (fun acc (p, j, a, n) => match acc with
    | (p', j', a', n') :: r => if j == j' && p' + n' == p && a' + n' == a then (p', j, a', n' + n) :: r else (p, j, a, n) :: acc
    | [] => [(p, j, a, n)]) []).reverse

/-- States node `i` as a sum of pieces, in terms of quotients of the source nodes by powers of two. -/
def recordPieces (g : MVarId) (s : St) (i : Nat) (raw : Expr) (args : List Info) (l : Pieces) (hi : Nat) :
    MetaM (MVarId × St) := g.withContext do
  let l := mergePieces l
  let rawT := cleanTy (← instantiateMVars (← inferType raw))
  let raw ← mkExpectedTypeHint raw rawT
  let quo (j k : Nat) : Expr := if k = 0 then natE s (.n j) else mkNatDiv' (natE s (.n j)) (lit (2 ^ k))
  let sc (k : Nat) (e : Expr) : Expr := if k = 0 then e else mkNatMul (lit (2 ^ k)) e
  let mut lhs := natE s (.n i)
  let mut rhs : Option Expr := none
  let mut srcs := []
  let mut top := 0
  for (p, j, a, n) in l do
    let x ← atomInfo s (.n j)
    srcs := x.hiP :: srcs
    if a + n < bitsOf x.hi then lhs := mkNatAdd lhs (sc (p + n) (quo j (a + n)))
    rhs := some (match rhs with | none => sc p (quo j a) | some r => mkNatAdd r (sc p (quo j a)))
    top := top + 2 ^ p * min (2 ^ n - 1) (x.hi / 2 ^ a)
  let ty ← mkEq lhs (rhs.getD (lit 0))
  let fs := raw :: srcs ++ args.flatMap (fun a => a.hiP :: a.srcs ++ (if a.sl.isEmpty then [] else a.facts.take 1))
  let some p ← omegaFrom fs ty | throwError "pieces of node {i}: {ty} from {rawT}"
  let sI : List Info := srcs.map fun h => { hi := 0, hiP := h }
  let rI : Info := { hi := 0, hiP := raw }
  let (g, s') ← record g s i p (rI :: sI ++ args.map ({ · with facts := [] })) (min hi top) 0 (match l with | [] => 64 | (p, _) :: _ => p)
  return (g, { s' with info := s'.info.insert i { s'.info[i]! with sl := l, srcs } })

def catFact (s : St) (l : List Slice) (prf : Expr) : MetaM (Expr × Nat × List Info × Nat) := do
  let p ← mkAppM ``n_cat #[prf]
  let ctx ← Simp.mkContext {} (congrTheorems := ← getSimpCongrTheorems) (simpTheorems := #[← (do
    let mut t : SimpTheorems := {}
    t ← t.addDeclToUnfold ``catNat
    t ← t.addDeclToUnfold ``Atom.eval
    for n in [``Nat.shiftRight_eq_div_pow, ``Nat.mul_zero, ``Nat.add_zero, ``Nat.pow_zero, ``Nat.div_one] do
      t ← t.addConst n
    pure t)])
  let ty ← instantiateMVars (← inferType p)
  let (r, _) ← simp ty ctx
  let p ← match r.proof? with
    | some e => mkEqMP e p
    | none => mkExpectedTypeHint p r.expr
  let mut hi := 0; let mut pos := 0; let mut infos := []; let mut tz := 64
  for x in l do
    let a ← atomInfo s x.src
    infos := a :: infos
    let v := min (a.hi / 2 ^ x.lo) (2 ^ x.len - 1)
    if v > 0 then tz := min tz pos
    hi := hi + v * 2 ^ pos
    pos := pos + x.len
  return (p, hi, infos, tz)

partial def natLoop (g : MVarId) (hs : FVarId) (s : St) : MetaM (List MVarId) := do
  let saved ← saveState
  let g0 := g
  let some (it, g, hs) ← pop g hs | return [← g.tryClear hs]
  if let .app .. := it then
    saved.restore
    return [g0]
  let go (r : MVarId × St) (e : Expr) : MetaM (List MVarId) := do natLoop (← r.1.tryClear e.fvarId!) hs r.2
  g.withContext do
  match it with
  | .cat i l e =>
    let (p, hi, infos, tz) ← catFact s l e
    let mut ps : Option Pieces := some []
    let mut pos := 0
    for x in l do
      let a ← atomInfo s x.src
      ps := do pure ((← ps) ++ cutPieces (← piecesOf x.src a) x.lo x.len pos)
      pos := pos + x.len
    match ps with
    | some q => go (← recordPieces g s i p infos q hi) e
    | none => go (← record g s i p infos hi 0 tz) e
  | .op i o a b c e =>
    let x ← atomInfo s a; let y ← atomInfo s b; let z ← atomInfo s c
    let alias (lem : Name) (h : Expr) (src : Atom) (v : Info) : MetaM (List MVarId) := do
      let p ← mkAppM ``n_eq #[← mkAppM lem #[e, h]]
      let ty ← mkEq (toNatE (mkApp s.σ (lit i))) (natE s src)
      go (← record g s i (← mkExpectedTypeHint p ty) [v] v.hi v.lo v.tz) e
    let cc := c
    let zeroI ← atomInfo s (.c 0)
    let ones := two64 - 1
    -- splits on the value of a node that is `u` or `v`, then treats the statement again
    let split (j : Nat) (v : Info) (u w : Nat) : MetaM (List MVarId) := do
      let n := toNatE (mkApp s.σ (lit j))
      let p := mkOr (← mkEq n (lit u)) (← mkEq n (lit w))
      let some prf ← (do
        if let some q ← omegaFrom v.bounds p then return some q
        if let some q ← omegaFrom (v.bounds ++ v.facts.take 3) p then return some q
        omegaFrom (← allFacts) p) | throwError "node {j} is not {u} or {w}"
      let (h, g) ← note g (Name.mkSimple s!"s{j}") p prf
      let cs ← g.cases h.fvarId!
      let mut res := []
      for (c, val) in cs.toList.zip [u, w] do
        let g ← c.mvarId.rename c.fields[0]!.fvarId! (Name.mkSimple s!"s{j}")
        res := res ++ (← g.withContext do
          let q := c.fields[0]!
          let v' := { v with hi := val, lo := val, hiP := ← mkAppM ``Nat.le_of_eq #[q], loP := some (← mkAppM ``Nat.le_of_eq #[← mkEqSymm q]) }
          -- put the statement back
          let t ← instantiateMVars (← hs.getType)
          let #[F, σ, _, r] := t.getAppArgs | unreachable!
          let at' (a : Atom) : Expr := match a with
            | .c v => mkApp (mkConst ``Atom.c) (wLit v.toNat)
            | .n k => mkApp (mkConst ``Atom.n) (lit k)
          let st := mkApp4 (mkConst ``Stmt.op) o (at' a) (at' b) (at' cc)
          let ty := mkApp4 (mkConst ``Sat) F σ (lit i) (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Stmt) st r)
          let (h', g) ← note g `hs ty (← mkExpectedTypeHint (← mkAppM ``And.intro #[e, mkFVar hs]) ty)
          let g ← (← g.clear hs).tryClear e.fvarId!
          natLoop g h'.fvarId! { s with info := s.info.insert j v' })
      return res
    let node? : Atom → Option Nat | .n j => some j | _ => none
    let pairWith (nm : Name) := s.sums.find? fun (n, a', b', c', _, _) => n == nm && a' == a && b' == b && c' == c
    if let (some u, some v, some w) := (x.known, y.known, z.known) then
      let val ← natOf (toNatE (mkApp4 (mkConst ``Op.eval) o (wLit u) (wLit v) (wLit w)))
      let p ← mkAppM ``n_const #[lit u, lit v, lit w, e, ← valP s a x u, ← valP s b y v, ← valP s c z w]
      let p ← mkExpectedTypeHint p (← mkEq (natE s (.n i)) (lit val))
      return ← go (← record g s i p [] val val (tzOf val)) e
    match o.getAppFn.constName! with
    | ``Op.add =>
      if x.hi + y.hi < two64 then
        let some h ← omegaFrom [← leP s a x x.hi, ← leP s b y y.hi] (← mkLt (mkNatAdd (toNatE (atomE s.σ a)) (toNatE (atomE s.σ b))) (lit two64))
          <||> (do pure (some (← decideProof (← mkLt (mkNatAdd (toNatE (atomE s.σ a)) (toNatE (atomE s.σ b))) (lit two64))))) | throwError "add"
        go (← record g s i (← mkAppM ``n_add' #[e, h]) [x, y] (x.hi + y.hi) (x.lo + y.lo) (min x.tz y.tz)) e
      else
        let r ← record g s i (← mkAppM ``n_add #[e]) [x, y] ones
        let e' ← mkAppM ``add_adc #[e]
        natLoop r.1 hs { r.2 with sums := (``Op.adc, a, b, .c 0, i, e') :: s.sums }
    | ``Op.sub =>
      if x.known == some 0 && y.hi == 1 && y.lo == 0 then split (node? b).get! y 0 1
      else
        let (lo, hi) := if x.lo ≥ y.hi then (x.lo - y.hi, x.hi - y.lo)
          else if x.hi < y.lo then (two64 + x.lo - y.hi, two64 + x.hi - y.lo) else (0, ones)
        if x.lo ≥ y.hi && x.known != some 0 then
          let some h ← omegaFrom (x.bounds ++ y.bounds) (← mkLE (natE s b) (natE s a)) | throwError "sub"
          let h ← mkExpectedTypeHint h (← mkLE (toNatE (atomE s.σ b)) (toNatE (atomE s.σ a)))
          go (← record g s i (← mkAppM ``n_sub_le #[e, h]) [x, y] hi lo) e
        else
          let r ← record g s i (← mkAppM ``n_sub #[e]) [x, y] hi lo
          let e' ← mkAppM ``sub_sbb #[e]
          natLoop r.1 hs { r.2 with sums := (``Op.sbb, a, b, .c 0, i, e') :: s.sums }
    | ``Op.mux =>
      if x.known == some 0 then alias ``mux_zero (← valP s a x 0) c z
      else if x.known == some 1 then alias ``mux_one (← valP s a x 1) b y
      else split (node? a).get! x 0 1
    | ``Op.adc =>
      let hi := x.hi + y.hi + z.hi
      let r ← if hi < two64 then do
          let some h ← omegaFrom [x.hiP, y.hiP, z.hiP] (← mkLt (mkNatAdd (mkNatAdd (natE s a) (natE s b)) (natE s c)) (lit two64)) | throwError "adc"
          let t (u : Atom) := toNatE (atomE s.σ u)
          let h ← mkExpectedTypeHint h (← mkLt (mkNatAdd (mkNatAdd (t a) (t b)) (t c)) (lit two64))
          record g s i (← mkAppM ``n_adc' #[e, ← leP s c z 1, h]) [x, y, z] hi (x.lo + y.lo + z.lo)
        else record g s i (← mkAppM ``n_adc #[e, ← leP s c z 1]) [x, y, z] ones
      natLoop r.1 hs { r.2 with sums := (``Op.adc, a, b, c, i, e) :: s.sums }
    | ``Op.sbb =>
      let r ← record g s i (← mkAppM ``n_sbb #[e, ← leP s c z 1]) [x, y, z] ones
      natLoop r.1 hs { r.2 with sums := (``Op.sbb, a, b, c, i, e) :: s.sums }
    | ``Op.carry =>
      let hi := (x.hi + y.hi + z.hi) / two64
      match pairWith ``Op.adc with
      | some (_, _, _, _, j, e') =>
        let v ← atomInfo s (.n j)
        let (g, s') ← record g s i (← mkAppM ``n_adc_carry #[e', e, ← leP s c z 1]) [x, y, z, v] hi
        let nj := v.facts.head!
        let ni := s'.info[i]!.facts.head!
        let s' := { s' with info := s'.info.insert j { v with facts := ni :: v.facts.tail } }
        let s' := { s' with info := s'.info.insert i { s'.info[i]! with facts := s'.info[i]!.facts.filter (· != nj) } }
        go (← (← g.tryClear nj.fvarId!).tryClear (if e'.isFVar then e' else e'.appArg!).fvarId!, s') e
      | none => go (← record g s i (← mkAppM ``n_carry #[e, ← leP s c z 1]) [x, y, z] hi) e
    | ``Op.borrow =>
      match pairWith ``Op.sbb with
      | some (_, _, _, _, j, e') =>
        let v ← atomInfo s (.n j)
        let (g, s') ← record g s i (← mkAppM ``n_sbb_borrow #[e', e, ← leP s c z 1]) [x, y, z, v] 1
        let nj := v.facts.head!
        let ni := s'.info[i]!.facts.head!
        let s' := { s' with info := s'.info.insert j { v with facts := ni :: v.facts.tail } }
        let s' := { s' with info := s'.info.insert i { s'.info[i]! with facts := s'.info[i]!.facts.filter (· != nj) } }
        go (← (← g.tryClear nj.fvarId!).tryClear (if e'.isFVar then e' else e'.appArg!).fvarId!, s') e
      | none => go (← record g s i (← mkAppM ``n_borrow #[e, ← leP s c z 1]) [x, y, z] 1) e
    | ``Op.and =>
      if x.known == some 0 then alias ``and_zero_l (← valP s a x 0) (.c 0) zeroI
      else if y.known == some 0 then alias ``and_zero_r (← valP s b y 0) (.c 0) zeroI
      else if x.known == some ones then alias ``and_ones_l (← valP s a x ones) b y
      else if y.known == some ones then alias ``and_ones_r (← valP s b y ones) a x
      else if let some k := y.known.bind isLowMask then
        let h ← mkExpectedTypeHint (← valP s b y y.hi) (← mkEq (toNatE (atomE s.σ b)) (mkNatSub (mkNatPow (lit 2) (lit k)) (lit 1)))
        go (← recordPieces g s i (← mkAppM ``n_and_low #[lit k, e, h]) [x] (cutPieces (piecesOf a x).get! 0 k 0) (min x.hi y.hi)) e
      else if let some k := x.known.bind isLowMask then
        let h ← mkExpectedTypeHint (← valP s a x x.hi) (← mkEq (toNatE (atomE s.σ a)) (mkNatSub (mkNatPow (lit 2) (lit k)) (lit 1)))
        go (← recordPieces g s i (← mkAppM ``n_and_low' #[lit k, e, h]) [y] (cutPieces (piecesOf b y).get! 0 k 0) (min x.hi y.hi)) e
      else
        try split (node? b).get! y 0 ones
        catch _ => try split (node? a).get! x 0 ones
          catch _ => go (← record g s i (← mkAppM ``n_and_le #[e]) [x, y] (min x.hi y.hi)) e
    | ``Op.or =>
      if x.known == some 0 then alias ``or_zero_l (← valP s a x 0) b y
      else if y.known == some 0 then alias ``or_zero_r (← valP s b y 0) a x
      else if x.known == some ones then alias ``or_ones_l (← valP s a x ones) a x
      else if y.known == some ones then alias ``or_ones_r (← valP s b y ones) b y
      else
        let tryAdd (lem : Name) (u : Atom) (ui : Info) (v : Atom) (vi : Info) : MetaM (Option Expr) := do
          let k := vi.tz
          if k == 0 || ui.hi ≥ 2 ^ k then return none
          let h1 ← mkExpectedTypeHint (← mkAppM ``Nat.lt_of_le_of_lt #[← leP s u ui ui.hi, ← decideProof (← mkLt (lit ui.hi) (lit (2 ^ k)))])
            (← mkLt (toNatE (atomE s.σ u)) (mkNatPow (lit 2) (lit k)))
          let some h2 ← omegaFrom vi.facts (← mkEq (mkNatMod (natE s v) (lit (2 ^ k))) (lit 0)) | return none
          let h2 ← mkExpectedTypeHint h2 (← mkEq (mkNatMod (toNatE (atomE s.σ v)) (mkNatPow (lit 2) (lit k))) (lit 0))
          return some (← mkAppM lem #[lit k, e, h1, h2])
        let joined (p : Expr) : MetaM (MVarId × St) :=
          match piecesOf a x, piecesOf b y with
          | some u, some v => recordPieces g s i p [x, y] (u ++ v) (x.hi + y.hi)
          | _, _ => record g s i p [x, y] (x.hi + y.hi) 0 (min x.tz y.tz)
        if let some p ← tryAdd ``n_or_add a x b y then go (← joined p) e
        else if let some p ← tryAdd ``n_or_add' b y a x then go (← joined p) e
        else go (← record g s i (← mkAppM ``n_or_le #[e]) [x, y] (x.hi + y.hi) (max x.lo y.lo)) e
    | ``Op.xor =>
      if x.known == some 0 then alias ``xor_zero_l (← valP s a x 0) b y
      else if y.known == some 0 then alias ``xor_zero_r (← valP s b y 0) a x
      else if y.known == some ones then go (← record g s i (← mkAppM ``n_not #[e, ← valP s b y ones]) [x] (ones - x.lo) (ones - x.hi)) e
      else if x.known == some ones then go (← record g s i (← mkAppM ``n_not' #[e, ← valP s a x ones]) [y] (ones - y.lo) (ones - y.hi)) e
      else go (← record g s i (← mkAppM ``n_xor_cases #[e]) [x, y] ones) e
    | ``Op.tern =>
      if x.known == some 0 then alias ``sel_zero (← valP s a x 0) c z
      else if x.known == some ones then alias ``sel_ones (← valP s a x ones) b y
      else split (node? a).get! x 0 ones
    | ``Op.shr =>
      let some k := y.known | throwError "variable shift"
      go (← recordPieces g s i (← mkAppM ``n_shr #[lit k, e, ← valP s b y k, ← decideProof (← mkLt (lit k) (lit 64))]) [x] (cutPieces (piecesOf a x).get! k 64 0) (x.hi / 2 ^ k)) e
    | ``Op.shl =>
      let some k := y.known | throwError "variable shift"
      let lt ← decideProof (← mkLt (lit k) (lit 64))
      if x.hi * 2 ^ k < two64 then
        let some h ← omegaFrom [← leP s a x x.hi] (← mkLt (mkNatMul (toNatE (atomE s.σ a)) (lit (2 ^ k))) (lit two64)) | throwError "shl"
        let h ← mkExpectedTypeHint h (← mkLt (mkNatMul (toNatE (atomE s.σ a)) (mkNatPow (lit 2) (lit k))) (lit two64))
        go (← recordPieces g s i (← mkAppM ``n_shl' #[lit k, e, ← valP s b y k, lt, h]) [x] (cutPieces (piecesOf a x).get! 0 (64 - k) k) (x.hi * 2 ^ k)) e
      else go (← recordPieces g s i (← mkAppM ``n_shl #[lit k, e, ← valP s b y k, lt]) [x] (cutPieces (piecesOf a x).get! 0 (64 - k) k) (two64 - 2 ^ k)) e
    | ``Op.ext =>
      let lo ← natOf (o.getArg! 0); let len ← natOf (o.getArg! 1)
      go (← recordPieces g s i (← mkAppM ``n_ext #[e]) [x] (cutPieces (piecesOf a x).get! lo len 0) (min (x.hi / 2 ^ lo) (2 ^ len - 1))) e
    | ``Op.eqz => go (← record g s i (← mkAppM ``n_eqz #[e]) [x] 1) e
    | ``Op.ltu => go (← record g s i (← mkAppM ``n_ltu #[e]) [x, y] 1) e
    | ``Op.sar =>
      go (← record g s i (← mkAppM ``n_sar63 #[e, ← mkExpectedTypeHint y.loP.get! (← mkLE (lit 63) (toNatE (atomE s.σ b)))]) [x] ones) e
    | ``Op.mul =>
      let r ← record g s i (← mkAppM ``n_mul #[e]) [x, y] ones
      natLoop r.1 hs { r.2 with sums := (``Op.mul, a, b, c, i, e) :: s.sums }
    | ``Op.umulh =>
      let hb ← mkAppM ``Nat.mul_le_mul #[← leP s a x x.hi, ← leP s b y y.hi]
      let hbT := cleanTy (← mkLE (mkNatMul (toNatE (atomE s.σ a)) (toNatE (atomE s.σ b))) (lit (x.hi * y.hi)))
      let (hb, g) ← note g (Name.mkSimple s!"p{i}") hbT (← mkExpectedTypeHint hb hbT)
      let pi : Info := { hi := 0, hiP := hb }
      match pairWith ``Op.mul with
      | some (_, _, _, _, j, e') =>
        let v ← atomInfo s (.n j)
        let (g, s') ← g.withContext do record g s i (← mkAppM ``n_mul_pair #[e', e]) [pi] (x.hi * y.hi / two64)
        let nj := v.facts.head!
        let ni := s'.info[i]!.facts.head!
        let s' := { s' with info := s'.info.insert j { v with facts := ni :: v.facts.tail } }
        go (← (← g.tryClear nj.fvarId!).tryClear (if e'.isFVar then e' else e'.appArg!).fvarId!, s') e
      | none => go (← g.withContext do record g s i (← mkAppM ``n_umulh #[e]) [pi] (x.hi * y.hi / two64)) e
    | n => throwError "operation not handled: {n}"
  | _ => throwError "fn_nat: a call or a selection"

elab "fn_nat" : tactic => withMainContext do
  let hs ← getFVarId (mkIdent `hs)
  let σ := (← instantiateMVars (← hs.getType)).getArg! 1
  replaceMainGoal (← natLoop (← getMainGoal) hs { σ })

end NistP.Shell
