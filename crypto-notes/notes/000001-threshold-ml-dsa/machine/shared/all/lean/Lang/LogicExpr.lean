import Lang.LogicSide
import Lang.LogicRules
/-! Side goals, and the symbolic evaluation of expressions and slices. -/
namespace Threshold.Lang
theorem cat_one {b : Vec} {l : Bytes} (h : b.toList = l) : cat [b] = l := h
theorem cat_more {b c : Vec} {bs : List Vec} {l m : Bytes} (h : b.toList = l) (h' : cat (c :: bs) = m) : cat (b :: c :: bs) = l ++ m := by
  rw [← h, ← h']; rfl
theorem wp_xofI {O : Oracle} {vs : List Nat} {as : List Vec} {tr : Events} {Q : Post} {H : Events → Prop} {d : Dom} {dst : Slice}
    {parts : List Slice} {rs : List Region} {bs : List Vec} {a o n : Nat} {b A : Vec} {inp : Bytes}
    (hr : Regs vs as parts rs bs) (hd : Reg vs as dst ⟨a, o, n⟩ b) (ha : as.getD a #[] = A) (hi : cat bs = inp)
    (k : ∀ y : Vec, y.size = n → Bnd y 256 → y.toList = stream O d inp n → Q vs (as.set a (splice A o y)) tr) :
    wp O (.xof d dst parts) vs as tr Q H := wp_xof hr hd ha (hi ▸ k)
end Threshold.Lang
namespace Threshold.Vc
open Lean Meta Elab Tactic
open Threshold.Lang hiding Expr check trace value loop

/-- Runs a tactic on g; true if it closes g. -/
def tryTac (g : MVarId) (t : TSyntax `tactic) : TermElabM Bool := do
  let s ← saveState
  try
    let gs ← Term.withoutErrToSorry <| tryCatchRuntimeEx (Tactic.run g (evalTactic t)) fun _ => throwError "limit"
    if gs.isEmpty then return true else s.restore; return false
  catch _ => s.restore; return false

/-- The length of an array, with a proof of A.size = n. -/
partial def sizeOf (fs : Facts) (A : Expr) (fuel : Nat := 4) : TermElabM (Expr × Expr) := do
  let A := A.consumeMData
  if A.isAppOfArity ``wr 3 then
    let (n, p) ← sizeOf fs (A.getArg! 0)
    return (n, ← thm ``sz_wr [(`x, A.getArg! 2), (`A, A.getArg! 0), (`i, A.getArg! 1), (`n, n), (`h, p)])
  if A.isAppOfArity ``splice 3 then
    let (n, p) ← sizeOf fs (A.getArg! 0)
    return (n, ← thm ``sz_splice [(`A, A.getArg! 0), (`B, A.getArg! 2), (`o, A.getArg! 1), (`n, n), (`h, p)])
  if A.isAppOfArity ``zeros 1 then return (A.appArg!, ← thm ``size_zeros [(`n, A.appArg!)])
  if A.isAppOfArity ``List.toArray 2 && A.appArg!.isAppOfArity ``List.nil 1 then return (num 0, mkConst ``sz_empty)
  let sz := mkSize A
  for (t, p) in (match ← tableFact? A "size" with | some f => fs.push f | none => fs) do
    if let some (x, y) := eqOf t then
      if x == sz then
        if y.isAppOfArity ``Array.size 2 && fuel > 0 then
          let (n, q) ← sizeOf fs y.appArg! (fuel - 1)
          return (n, mkApp6 (mkConst ``Eq.trans [1]) nat x y n p q)
        if let some n ← closed? y then return (num n, p)
        return (y, p)
  if A.isAppOfArity ``slice 3 then
    let (m, p) ← sizeOf fs (A.getArg! 0)
    let g ← mkFreshExprSyntheticOpaqueMVar (mkNatLE (mkNatAdd (A.getArg! 1) (A.getArg! 2)) m)
    if ← tryTac g.mvarId! (← `(tactic| omega)) then
      return (A.getArg! 2, ← thm ``sz_slice [(`A, A.getArg! 0), (`o, A.getArg! 1), (`n, A.getArg! 2), (`m, m), (`h, p), (`h', g)])
  if let some n ← closed? sz then return (num n, rflN n)
  return (sz, rflE nat sz)

def isNum (t : Expr) : Bool := t.isConstOf ``Nat || t.isConstOf ``Int
/-- t is a statement of linear arithmetic, as far as its shape tells. -/
partial def arith (t : Expr) : Bool :=
  let t := t.consumeMData
  match t.getAppFn.constName?, t.getAppArgs with
  | some ``And, #[a, b] | some ``Or, #[a, b] | some ``Iff, #[a, b] => arith a || arith b
  | some ``Not, #[a] => arith a
  | some ``Eq, #[ty, _, _] | some ``Ne, #[ty, _, _] => isNum ty
  | some ``LT.lt, #[ty, _, _, _] | some ``LE.le, #[ty, _, _, _] | some ``GT.gt, #[ty, _, _, _] | some ``GE.ge, #[ty, _, _, _]
  | some ``Dvd.dvd, #[ty, _, _, _] => isNum ty
  | some ``False, _ => true
  | _, _ => t.isArrow && arith t.bindingDomain! && arith t.bindingBody!
/-- The terms that omega takes as unknowns. -/
partial def atoms (term : Expr) (acc : Array Expr) : Array Expr :=
  let e := term.consumeMData
  let add (x : Expr) (acc : Array Expr) := if acc.contains x then acc else acc.push x
  let lit (x : Expr) := !x.hasFVar && (x.find? fun y => y.isConst && !(y.constName!.getRoot == `Nat || y.constName!.getRoot.toString.startsWith "inst" ||
    [``OfNat.ofNat, ``HPow.hPow, ``HMul.hMul, ``HAdd.hAdd, ``HSub.hSub, ``Int, `Monoid.npow].contains y.constName!)).isNone
  if e.isArrow then atoms e.bindingBody! (atoms e.bindingDomain! acc) else
  if lit e then acc else
  match e.getAppFn.constName?, e.getAppArgs with
  | some ``And, #[a, b] | some ``Or, #[a, b] | some ``Iff, #[a, b] | some ``Eq, #[_, a, b] | some ``Ne, #[_, a, b]
  | some ``LT.lt, #[_, _, a, b] | some ``LE.le, #[_, _, a, b] | some ``GT.gt, #[_, _, a, b] | some ``GE.ge, #[_, _, a, b]
  | some ``Dvd.dvd, #[_, _, a, b] | some ``Min.min, #[_, _, a, b] | some ``Max.max, #[_, _, a, b]
  | some ``HAdd.hAdd, #[_, _, _, _, a, b] | some ``HSub.hSub, #[_, _, _, _, a, b] => atoms b (atoms a acc)
  | some ``Not, #[a] | some ``Neg.neg, #[_, _, a] | some ``Nat.cast, #[_, _, a] | some ``Int.toNat, #[a] | some ``Int.natAbs, #[a]
  | some ``Nat.succ, #[a] => atoms a acc
  | some ``ite, #[_, c, _, a, b] => atoms b (atoms a (atoms c (add e acc)))
  | some ``HMul.hMul, #[_, _, _, _, a, b] | some ``HDiv.hDiv, #[_, _, _, _, a, b] | some ``HMod.hMod, #[_, _, _, _, a, b]
  | some ``HPow.hPow, #[_, _, _, _, a, b] => atoms b (atoms a (if lit a && !e.isAppOf ``HPow.hPow || lit b then acc else add e acc))
  | _, _ => add e acc

/-- What is known of an unknown, beyond the hypotheses. -/
def atomFacts (fs : Facts) (x : Expr) : TermElabM Facts := do
  if x.hasLooseBVars || x.isFVar then return #[]
  if x.isAppOfArity ``Array.size 2 then
    unless x.getArg! 0 == nat do return #[]
    let (n, p) ← sizeOf fs x.appArg!
    return if n != x then #[(mkNatEq x n, p)] else #[]
  if !x.hasFVar then
    unless (← inferType x) == nat do return #[]
    if x.isConst then if let some n ← closed? x then return #[(mkNatEq x (num n), rflN n)]
  let mut out := #[]
  if let some (a, y) := binOf x ``HPow.hPow then
    if a.nat? == some 2 then out := out.push (mkNatLT (num 0) x, ← thm ``pow_pos' [(`y, y)])
  if x.isAppOf ``rd || x.isAppOf ``bit || x.isAppOf ``enc || x.isAppOf ``rotl || x.isAppOf ``ite || x.getAppNumArgs == 6 then
    if let some (n, p) ← ub fs x then out := out.push (mkNatLE x (num n), p)
  return out

/-- omega on g, from the hypotheses that share unknowns with it, and facts on these unknowns. -/
def omegaPlus (fs : Facts) (g : MVarId) : TermElabM Bool := do
  let t ← instantiateMVars (← g.getType)
  unless arith t do return false
  let mut rest := (fs.filter (arith ·.1)).map fun (t, p) => (atoms t #[], p)
  let mut seen := atoms t #[]
  let mut use := #[]
  let mut i := 0
  while i < seen.size do
    let x := seen[i]!
    i := i + 1
    let (hit, miss) := rest.partition fun f => f.1.contains x || f.1.isEmpty
    rest := miss
    for (as, p) in hit ++ (← atomFacts fs x).map fun (t, p) => (atoms t #[], mkApp2 (mkConst ``id [0]) t p) do
      use := use.push p
      for a in as do unless seen.contains a do seen := seen.push a
  let s ← saveState
  try
    tryCatchRuntimeEx (do
      let some g ← g.falseOrByContra (useClassical := true) | return true
      g.withContext do
        let old := (← getLCtx).foldl (fun a d => a.push d.toExpr) #[]
        let new := old.filter fun h => !(fs.any (·.2 == h))
        let new ← new.filterM fun h => return arith (← instantiateMVars (← inferType h))
        Omega.omega (new ++ use).toList g {}
      return true) fun _ => throwError "limit"
  catch _ => s.restore; return false

/-- Tries to close a side goal. -/
partial def discharge (fs : Facts) (g : MVarId) : TermElabM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData.headBeta
  if t.hasExprMVar then return false
  for (t', p) in fs do if t' == t then g.assign p; return true
  if let some (x, y) := relOf t ``LT.lt then
    if let some b ← closed? y then if let some (a, p) ← ub fs x then if a < b then
      g.assign (← thm ``lt_of_ub [(`x, x), (`y, y), (`a, num a), (`b, num b), (`hx, p), (`hy, rflN b), (`h, ltP a b)]); return true
  if let some (x, y) := relOf t ``LE.le then
    if let some b ← closed? y then if let some (a, p) ← ub fs x then if a ≤ b then
      g.assign (← thm ``le_of_ub [(`x, x), (`y, y), (`a, num a), (`b, num b), (`hx, p), (`hy, rflN b), (`h, leP a b)]); return true
  if let some (x, y) := eqOf t then
    if x == y then g.assign (rflE nat x); return true
  let t' ← whnfR t
  if t'.isAppOfArity ``Bnd 2 then
    if let some b ← closed? (t'.getArg! 1) then if let some (a, p) ← bnd fs (t'.getArg! 0) then if a ≤ b then
      g.assign (← thm ``bnd_goal [(`y, t'.getArg! 1), (`a, num a), (`b, num b), (`A, t'.getArg! 0), (`h, p), (`hy, rflN b), (`ha, leP a b)])
      return true
    for (u, p) in fs do
      if u.isAppOfArity ``Bnd 2 && u.getArg! 0 == t'.getArg! 0 then
        if ← withTransparency .instances (isDefEq u t') then g.assign p; return true
    let A := t'.getArg! 0; let L := t'.getArg! 1; let a := A.getAppArgs
    let sub (ts : List Expr) (k : Array Expr → MetaM Expr) : TermElabM Bool := do
      let ms ← ts.toArray.mapM (mkFreshExprSyntheticOpaqueMVar ·)
      unless ← ms.allM (discharge fs ·.mvarId!) do return false
      g.assign (← k ms); return true
    let B (x : Expr) := mkApp2 (mkConst ``Bnd) x L
    if A.isAppOfArity ``slice 3 then return ← sub [B a[0]!] fun m => thm ``Bnd.slice [(`a, a[0]!), (`o, a[1]!), (`n, a[2]!), (`L, L), (`h, m[0]!)]
    if A.isAppOfArity ``wr 3 then
      return ← sub [B a[0]!, mkNatLT a[2]! L] fun m => thm ``Bnd.wr [(`a, a[0]!), (`i, a[1]!), (`v, a[2]!), (`L, L), (`h, m[0]!), (`hv, m[1]!)]
    if A.isAppOfArity ``splice 3 then
      return ← sub [B a[0]!, B a[2]!] fun m => thm ``Bnd.splice [(`a, a[0]!), (`o, a[1]!), (`b, a[2]!), (`L, L), (`h, m[0]!), (`h', m[1]!)]
    if A.isAppOfArity ``zeros 1 then return ← sub [mkNatLT (num 0) L] fun m => thm ``Bnd.zeros [(`n, a[0]!), (`L, L), (`h, m[0]!)]
    return false
  if t.isAppOfArity ``And 2 then
    let ms ← t.getAppArgs.mapM (mkFreshExprSyntheticOpaqueMVar ·)
    if ← ms.allM (discharge fs ·.mvarId!) then g.assign (mkAppN (mkConst ``And.intro) (t.getAppArgs ++ ms)); return true
  if (eqOf t).isSome || (relOf t ``LT.lt).isSome || (relOf t ``LE.le).isSome then return ← omegaPlus fs g
  if ← tryTac g (← `(tactic| with_reducible first | assumption | rfl)) then return true
  omegaPlus fs g

structure Ctx where
  vs : Array Expr
  as : Array Expr
  vsE : Expr
  asE : Expr
  fs : Facts
  side : Refs

/-- A proof of t, or a new goal. -/
def Ctx.need (c : Ctx) (t : Expr) : TermElabM Expr := do
  let g ← mkFreshExprSyntheticOpaqueMVar t `side
  unless ← discharge c.fs g.mvarId! do c.side.push g.mvarId!
  return g

partial def listOf (e : Expr) : MetaM (Array Expr) := do
  let rec go (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
    let e ← if e.isAppOfArity ``List.cons 3 || e.isAppOfArity ``List.nil 1 then pure e else whnfD e
    if e.isAppOfArity ``List.cons 3 then go e.appArg! (acc.push e.appFn!.appArg!)
    else if e.isAppOfArity ``List.nil 1 then return acc
    else throwError "not a list literal: {e}"
  go e #[]
def mkList (t : Expr) (xs : Array Expr) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [0]) t x l) (mkApp (mkConst ``List.nil [0]) t)
def ctor (e : Expr) : MetaM (Name × Array Expr) := do
  let e ← if (← getEnv).find? e.getAppFn.constName! matches some (.ctorInfo _) then pure e else whnfD e
  return (e.getAppFn.constName!, e.getAppArgs)
def natOf (e : Expr) : MetaM Nat := do
  let some n ← closed? e | throwError "not a number: {e}"
  return n
def bitsOf (w : Expr) : MetaM Nat := natOf (mkApp (mkConst ``W.bits) w)
def emptyVec : Expr := mkApp2 (mkConst ``List.toArray [0]) nat (mkApp (mkConst ``List.nil [0]) nat)
def mkGetD (ty l : Expr) (i : Nat) (d : Expr) : Expr := mkApp4 (mkConst ``List.getD [0]) ty l (num i) d
/-- A proof of l.getD i d = entry i, from lemmas, so that the kernel unfolds no entry. -/
def nth (ty d : Expr) (l : Array Expr) (i : Nat) : MetaM Expr := do
  let k := min i l.size
  let mut tail := mkList ty l[k + 1:]
  let z := l.getD i d
  let mut p ← if i < l.size then thm ``nth_zero [(`α, ty), (`u, z), (`d, d), (`l, tail)] else thm ``nth_nil [(`α, ty), (`d, d), (`m, num (i - k))]
  if i < l.size then tail := mkApp3 (mkConst ``List.cons [0]) ty z tail
  for s in (List.range k).reverse do
    p ← thm ``nth_succ [(`α, ty), (`u, l[s]!), (`d, d), (`z, z), (`l, tail), (`n, num (i - s - 1)), (`m, num (i - s)), (`hm, rflN (i - s)), (`h, p)]
    tail := mkApp3 (mkConst ``List.cons [0]) ty l[s]! tail
  return p
def Ctx.ha (c : Ctx) (a : Nat) : MetaM Expr := nth vec emptyVec c.as a
def Ctx.arr (c : Ctx) (a : Nat) : Expr := c.as.getD a emptyVec
def natBin (cls inst fn : Name) (x y : Expr) : Expr :=
  mkApp6 (mkConst cls [0, 0, 0]) nat nat nat (mkApp2 (mkConst inst [0]) nat (mkConst fn)) x y
def isBit (e : Expr) : Option (Expr × Expr) := if e.isAppOfArity ``bit 2 then some (e.getArg! 0, e.getArg! 1) else none
def mkBit (p : Expr) : MetaM Expr := return mkApp2 (mkConst ``bit) p (← synthInstance (mkApp (mkConst ``Decidable) p))

/-- A proof of an arithmetical fact, if one is found. -/
def Ctx.prove? (c : Ctx) (t : Expr) : TermElabM (Option Expr) := do
  if !t.hasFVar && (t.find? (·.isConstOf ``rd)).isNone then
    let d := mkApp2 (mkConst ``Decidable.decide) t (← synthInstance (mkApp (mkConst ``Decidable) t))
    if (← withAtLeastTransparency .default (whnf d)).isConstOf ``Bool.true then
      return some (mkApp3 (mkConst ``of_decide_eq_true) t d.appArg! rflTrue)
    return none
  let g ← mkFreshExprSyntheticOpaqueMVar t
  if ← omegaPlus c.fs g.mvarId! then return some g else return none
/-- a + b and a - b in short forms -/
def addE (a b : Expr) : Expr := match a.nat?, b.nat? with
  | some x, some y => num (x + y)
  | some 0, _ => b
  | _, some 0 => a
  | _, some y => match binOf a ``HAdd.hAdd with
    | some (u, v) => (match v.nat? with | some x => mkNatAdd u (num (x + y)) | none => mkNatAdd a b)
    | none => mkNatAdd a b
  | _, _ => mkNatAdd a b
def subE (a b : Expr) : Expr :=
  let split (e : Expr) : Option Expr × Nat := match e.nat?, binOf e ``HAdd.hAdd with
    | some x, _ => (none, x)
    | _, some (u, v) => (match v.nat? with | some x => (some u, x) | none => (some e, 0))
    | _, _ => (some e, 0)
  if (split a).1 == (split b).1 then num ((split a).2 - (split b).2)
  else if b.nat? == some 0 then a
  else match binOf a ``HAdd.hAdd with
    | some (u, v) => if u == b then v else if v == b then u else mkNatSub a b
    | none => mkNatSub a b
def trans (t a b c p : Expr) (q : Option Expr) : Expr := match q with
  | some q => mkApp6 (mkConst ``Eq.trans [1]) t a b c p q
  | none => p
def mkSlice (A o n : Expr) : Expr := mkApp3 (mkConst ``slice) A o n

/-- rd A j, read through writes that are known to hit or to miss it. -/
partial def Ctx.thru (c : Ctx) (A j : Expr) : TermElabM (Expr × Option Expr) := do
  let a := A.getAppArgs
  let go (B k p : Expr) : TermElabM (Expr × Option Expr) := do
    let (v, q) ← c.thru B k
    return (v, some (trans nat (mkRd A j) (mkRd B k) v p q))
  if A.isAppOfArity ``wr 3 then
    let base := [(`A, a[0]!), (`i, a[1]!), (`v, a[2]!), (`j, j)]
    if a[1]! != j then if let some h ← c.prove? (mkApp3 (mkConst ``Ne [1]) nat j a[1]!) then
      return ← go a[0]! j (← thm ``thru_wr_ne ((`h, h) :: base))
    let (n, hn) ← sizeOf c.fs a[0]!
    if let some h ← c.prove? (mkAnd (mkNatEq j a[1]!) (mkNatLT a[1]! n)) then
      return (a[2]!, some (← thm ``thru_wr_eq ((`n, n) :: (`hn, hn) :: (`h, h) :: base)))
  if A.isAppOfArity ``splice 3 then
    let (m, hm) ← sizeOf c.fs a[2]!
    let base := [(`A, a[0]!), (`o, a[1]!), (`B, a[2]!), (`j, j), (`m, m), (`hm, hm)]
    if let some h ← c.prove? (mkOr (mkNatLT j a[1]!) (mkNatLE (mkNatAdd a[1]! m) j)) then return ← go a[0]! j (← thm ``thru_out ((`h, h) :: base))
    let (n, hn) ← sizeOf c.fs a[0]!
    let k := subE j a[1]!
    if let some h ← c.prove? (mkAnd (mkNatEq j (mkNatAdd a[1]! k)) (mkAnd (mkNatLT k m) (mkNatLT j n))) then
      return ← go a[2]! k (← thm ``thru_in ((`k, k) :: (`n, n) :: (`hn, hn) :: (`h, h) :: base))
  if A.isAppOfArity ``slice 3 then
    let k := addE a[1]! j
    if let some h ← c.prove? (mkAnd (mkNatLT j a[2]!) (mkNatEq (mkNatAdd a[1]! j) k)) then
      return ← go a[0]! k (← thm ``thru_slice [(`A, a[0]!), (`o, a[1]!), (`n, a[2]!), (`j, j), (`k, k), (`h, h)])
  if A.isAppOfArity ``zeros 1 then return (num 0, some (← thm ``rd_zeros [(`n, a[0]!), (`i, j)]))
  return (mkRd A j, none)

/-- slice A o n, cut through writes that are known to hit or to miss it. -/
partial def Ctx.cut (c : Ctx) (A o n : Expr) : TermElabM (Expr × Option Expr) := do
  let a := A.getAppArgs
  let go (B k p : Expr) : TermElabM (Expr × Option Expr) := do
    let (v, q) ← c.cut B k n
    return (v, some (trans vec (mkSlice A o n) (mkSlice B k n) v p q))
  if n.nat? == some 0 then return (emptyVec, some (← thm ``slice_zero [(`a, A), (`o, o)]))
  if o.nat? == some 0 then
    let (j, hj) ← sizeOf c.fs A
    if let some h ← c.prove? (mkAnd (mkNatEq o (num 0)) (mkNatEq n j)) then
      return (A, some (← thm ``cut_all [(`A, A), (`j, j), (`o, o), (`n, n), (`hn, hj), (`h, h)]))
  if A.isAppOfArity ``wr 3 then
    if let some h ← c.prove? (mkOr (mkNatLT a[1]! o) (mkNatLE (mkNatAdd o n) a[1]!)) then
      return ← go a[0]! o (← thm ``cut_wr [(`A, a[0]!), (`i, a[1]!), (`v, a[2]!), (`o, o), (`n, n), (`h, h)])
  if A.isAppOfArity ``splice 3 then
    let (m, hm) ← sizeOf c.fs a[2]!
    let base := [(`A, a[0]!), (`p, a[1]!), (`B, a[2]!), (`o, o), (`n, n), (`m, m), (`hm, hm)]
    if let some h ← c.prove? (mkOr (mkNatLE (mkNatAdd o n) a[1]!) (mkNatLE (mkNatAdd a[1]! m) o)) then
      return ← go a[0]! o (← thm ``cut_out ((`h, h) :: base))
    let (j, hj) ← sizeOf c.fs a[0]!
    let fit := mkNatLE (mkNatAdd a[1]! m) j
    if let some h ← c.prove? (mkAnd (mkNatEq o a[1]!) (mkAnd (mkNatEq n m) fit)) then
      return (a[2]!, some (← thm ``cut_same ((`j, j) :: (`hn, hj) :: (`h, h) :: base)))
    let k := subE o a[1]!
    if let some h ← c.prove? (mkAnd (mkNatEq o (mkNatAdd a[1]! k)) (mkAnd (mkNatLE (mkNatAdd k n) m) fit)) then
      return ← go a[2]! k (← thm ``cut_in ((`k, k) :: (`j, j) :: (`hn, hj) :: (`h, h) :: base))
  if A.isAppOfArity ``slice 3 then
    let k := addE a[1]! o
    if let some h ← c.prove? (mkAnd (mkNatLE (mkNatAdd o n) a[2]!) (mkNatEq (mkNatAdd a[1]! o) k)) then
      return ← go a[0]! k (← thm ``cut_slice [(`A, a[0]!), (`p, a[1]!), (`m, a[2]!), (`o, o), (`n, n), (`k, k), (`h, h)])
  if A.isAppOfArity ``zeros 1 then
    if let some h ← c.prove? (mkNatLE (mkNatAdd o n) a[0]!) then
      return (mkApp (mkConst ``zeros) n, some (← thm ``cut_zeros [(`m, a[0]!), (`o, o), (`n, n), (`h, h)]))
  return (mkSlice A o n, none)

/-- The value of an operation, with a proof of op.eval w x y = some v. -/
def evalOp (c : Ctx) (op : Name) (w x y : Expr) : TermElabM (Expr × Expr) := do
  let B ← bitsOf w
  let L := mkPow2 (num B)
  let base := [(`x, x), (`y, y), (`w, w), (`L, L), (`B, num B), (`hL, rflN (2 ^ B)), (`hB, rflN B)]
  let mod (a b : Expr) := natBin ``HMod.hMod ``instHMod ``Nat.instMod a b
  let div (a b : Expr) := natBin ``HDiv.hDiv ``instHDiv ``Nat.instDiv a b
  let amount := c.need (mkNatLT y (num B))
  let logic (plain onBits : Name) (con inst : Name) (v : Expr) : TermElabM (Expr × Expr) := do
    if let (some (p, i), some (q, j)) := (isBit x, isBit y) then
      return (mkApp2 (mkConst ``bit) (mkApp2 (mkConst con) p q) (mkApp4 (mkConst inst) p q i j), ← thm onBits [(`w, w), (`p, p), (`q, q)] [i, j])
    return (v, ← thm plain base)
  match op with
  | ``Op.add => let v := mkNatAdd x y; return (v, ← thm ``op_add ((`h, ← c.need (mkNatLT v L)) :: base))
  | ``Op.sub => return (mkNatSub x y, ← thm ``op_sub ((`h, ← c.need (mkNatLE y x)) :: base))
  | ``Op.mul => let v := mkNatMul x y; return (v, ← thm ``op_mul ((`h, ← c.need (mkNatLT v L)) :: base))
  | ``Op.shl =>
    if x.nat? == some 1 then return (mkPow2 y, ← thm ``op_shl_one ((`h1, ← amount) :: base))
    let v := mkNatMul x (mkPow2 y)
    return (v, ← thm ``op_shl ((`h1, ← amount) :: (`h2, ← c.need (mkNatLT v L)) :: base))
  | ``Op.wadd => return (mod (mkNatAdd x y) L, ← thm ``op_wadd base)
  | ``Op.wsub => return (mod (mkNatSub (mkNatAdd x L) y) L, ← thm ``op_wsub base)
  | ``Op.wmul => return (mod (mkNatMul x y) L, ← thm ``op_wmul base)
  | ``Op.wshl => return (mod (mkNatMul x (mkPow2 y)) L, ← thm ``op_wshl ((`h1, ← amount) :: base))
  | ``Op.mulhi => return (div (mkNatMul x y) L, ← thm ``op_mulhi base)
  | ``Op.and =>
    if let some m := y.nat? then
      let k := Nat.log2 (m + 1)
      if m + 1 == 2 ^ k && (isBit x).isNone then return (mod x (mkPow2 (num k)), ← thm ``op_and_mask ((`k, num k) :: (`h, rflN m) :: base))
    logic ``op_and ``op_and_bit ``And ``instDecidableAnd (← mkAppM ``HAnd.hAnd #[x, y])
  | ``Op.or => logic ``op_or ``op_or_bit ``Or ``instDecidableOr (← mkAppM ``HOr.hOr #[x, y])
  | ``Op.xor =>
    if let (some (p, i), some 1) := (isBit x, y.nat?) then
      return (mkApp2 (mkConst ``bit) (mkNot p) (mkApp2 (mkConst ``instDecidableNot) p i), ← thm ``op_xor_bit [(`w, w), (`p, p)] [i])
    return (← mkAppM ``HXor.hXor #[x, y], ← thm ``op_xor base)
  | ``Op.shr => return (div x (mkPow2 y), ← thm ``op_shr ((`h1, ← amount) :: base))
  | ``Op.rotl => return (mkApp3 (mkConst ``rotl) w x y, ← thm ``op_rotl ((`h1, ← amount) :: base))
  | ``Op.div => return (div x y, ← thm ``op_div ((`h, ← c.need (mkNatLT (num 0) y)) :: base))
  | ``Op.mod => return (mod x y, ← thm ``op_mod ((`h, ← c.need (mkNatLT (num 0) y)) :: base))
  | ``Op.lt => return (← mkBit (mkNatLT x y), ← thm ``op_lt base)
  | ``Op.le => return (← mkBit (mkNatLE x y), ← thm ``op_le base)
  | ``Op.eq => return (← mkBit (mkNatEq x y), ← thm ``op_eq base)
  | ``Op.ne => return (← mkBit (mkApp3 (mkConst ``Ne [1]) nat x y), ← thm ``op_ne base)
  | _ => throwError "unknown operator {op}"

/-- The value of e, with a proof of Val vs as e v. Operations on literals are folded. -/
partial def evalE (c : Ctx) (e : Expr) : TermElabM (Expr × Expr) := do
  let (k, a) ← ctor e
  let st := [(`vs, c.vsE), (`as, c.asE)]
  let fold (r : Expr × Expr) : TermElabM (Expr × Expr) := do
    if r.1.hasFVar || r.1.nat?.isSome || (isBit r.1).isSome || (r.1.find? (·.isConstOf ``rd)).isSome then return r
    let some n ← closed? r.1 | return r
    return (num n, ← thm ``Val.cast ((`e, e) :: (`v, r.1) :: (`x, num n) :: (`h, r.2) :: (`hv, rflN n) :: st))
  match k with
  | ``Lang.Expr.lit => let v := num (← natOf a[0]!); return (v, ← thm ``Val.lit ((`n, v) :: st))
  | ``Lang.Expr.var =>
    let v := c.vs.getD (← natOf a[0]!) (num 0)
    return (v, ← thm ``Val.var ((`x, a[0]!) :: (`v, v) :: (`h, ← nth nat (num 0) c.vs (← natOf a[0]!)) :: st))
  | ``Lang.Expr.len =>
    let A := c.arr (← natOf a[0]!)
    let (n, p) ← sizeOf c.fs A
    return (n, ← thm ``Val.len ((`a, a[0]!) :: (`A, A) :: (`n, n) :: (`ha, ← c.ha (← natOf a[0]!)) :: (`hn, p) :: st))
  | ``Lang.Expr.get =>
    let A := c.arr (← natOf a[0]!)
    let (n, p) ← sizeOf c.fs A
    let (j, q) ← evalE c a[1]!
    let pf ← thm ``Val.get ((`a, a[0]!) :: (`A, A) :: (`n, n) :: (`i, a[1]!) :: (`j, j) :: (`ha, ← c.ha (← natOf a[0]!)) :: (`hn, p) :: (`hi, q) ::
      (`hj, ← c.need (mkNatLT j n)) :: st)
    let (v, r) ← c.thru A j
    let known := c.fs.findSome? fun (t, p) => (eqOf t).bind fun (x, y) => if x == v && !v.isFVar && (y.isFVar || y.nat?.isSome) then some (y, p) else none
    let (v, r) := match known, r with
      | some (y, p), some r => (y, some (trans nat (mkRd A j) v y r (some p)))
      | some (y, p), none => (y, some p)
      | none, r => (v, r)
    let some r := r | return (mkRd A j, pf)
    return (v, ← thm ``Val.cast ((`e, e) :: (`v, mkRd A j) :: (`x, v) :: (`h, pf) :: (`hv, r) :: st))
  | ``Lang.Expr.tab =>
    let A := mkApp (mkConst ``Table.data) a[0]!
    let (n, p) ← sizeOf c.fs A
    let (j, q) ← evalE c a[1]!
    return (mkRd A j, ← thm ``Val.tab ((`T, a[0]!) :: (`n, n) :: (`i, a[1]!) :: (`j, j) :: (`hn, p) :: (`hi, q) ::
      (`hj, ← c.need (mkNatLT j n)) :: st))
  | ``Lang.Expr.bin =>
    let (x, p) ← evalE c a[2]!
    let (y, q) ← evalE c a[3]!
    let (v, r) ← evalOp c (← ctor a[0]!).1 a[1]! x y
    fold (v, ← thm ``Val.bin ((`op, a[0]!) :: (`w, a[1]!) :: (`a, a[2]!) :: (`b, a[3]!) :: (`x, x) :: (`y, y) :: (`v, v) :: (`ha, p) :: (`hb, q) ::
      (`h, r) :: st))
  | ``Lang.Expr.sel =>
    let (v, r) ← evalE c a[0]!
    let (x, p) ← evalE c a[1]!
    let (y, q) ← evalE c a[2]!
    let base := (`c, a[0]!) :: (`a, a[1]!) :: (`b, a[2]!) :: (`x, x) :: (`y, y) :: (`v, v) :: (`hc, r) :: (`ha, p) :: (`hb, q) :: st
    if let some (pr, i) := isBit v then return (mkApp5 (mkConst ``ite [1]) nat pr i x y, ← thm ``Val.selBit ((`p, pr) :: base) [i])
    let pr := mkNatEq v (num 1)
    return (mkApp5 (mkConst ``ite [1]) nat pr (mkApp2 (mkConst ``instDecidableEqNat) v (num 1)) x y,
      ← thm ``Val.sel ((`h, ← c.need (mkNatLE v (num 1))) :: base))
  | ``Lang.Expr.low | ``Lang.Expr.fit =>
    let B ← bitsOf a[0]!
    let L := mkPow2 (num B)
    let (v, p) ← evalE c a[1]!
    let base := (`w, a[0]!) :: (`L, L) :: (`e, a[1]!) :: (`v, v) :: (`hL, rflN (2 ^ B)) :: (`h, p) :: st
    if k == ``Lang.Expr.low then fold (natBin ``HMod.hMod ``instHMod ``Nat.instMod v L, ← thm ``Val.low base)
    else return (v, ← thm ``Val.fit ((`hv, ← c.need (mkNatLT v L)) :: base))
  | _ => throwError "unknown expression {e}"

structure RegE where
  (a : Nat) (off len r content proof : Expr) (whole : Bool)
  deriving Inhabited

/-- A slice: region, content, and a proof of Reg vs as x r content. -/
def evalS (c : Ctx) (x : Expr) : TermElabM RegE := do
  let (_, s) ← ctor x
  let a ← natOf s[0]!
  let A := c.arr a
  let (n, p) ← sizeOf c.fs A
  let (o, ho) ← evalE c s[1]!
  let (l, hl) ← evalE c s[2]!
  let base := [(`vs, c.vsE), (`as, c.asE), (`a, s[0]!), (`A, A), (`n, n), (`off, s[1]!), (`len, s[2]!), (`o, o), (`l, l), (`ha, ← c.ha a), (`hn, p),
    (`ho, ho), (`hl, hl)]
  let r := mkApp3 (mkConst ``Region.mk) s[0]! o l
  if o.nat? == some 0 && (l == n || (l.nat?.isSome && (← closed? n) == l.nat?)) then
    return ⟨a, o, l, r, A, ← thm ``Reg.all ((`n, l) :: base), true⟩
  let pf ← thm ``Reg.part ((`h, ← c.need (mkNatLE (mkNatAdd o l) n)) :: base)
  let (b, some q) ← c.cut A o l | return ⟨a, o, l, r, mkSlice A o l, pf, false⟩
  return ⟨a, o, l, r, b, ← thm ``Reg.cast [(`A, mkSlice A o l), (`B, b), (`vs, c.vsE), (`as, c.asE), (`s, x), (`r, r), (`h, pf), (`e, q)], false⟩

end Threshold.Vc
