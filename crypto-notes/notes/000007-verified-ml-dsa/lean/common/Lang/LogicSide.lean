import Lean
import Lang.LogicBound
/-! Side goals of the program logic: facts drawn from the hypotheses, sizes, and literal upper bounds of terms and tables. -/
namespace MlDsa.Vc
open Lean Meta Elab Tactic
open MlDsa.Lang hiding Expr check trace value loop

/-- The theorem n on arguments given by the names of its binders. Nothing is checked here; the kernel checks the proof. -/
def thm (n : Name) (args : List (Name × Expr)) (insts : List Expr := []) : MetaM Expr := do
  let mut t := (← getConstInfo n).type
  let mut out := #[]
  let mut insts := insts
  while t.isForall do
    if t.bindingInfo! == .instImplicit then
      let i :: r := insts | throwError "thm {n}: instance missing"
      out := out.push i; insts := r
    else
      let some v := args.lookup t.bindingName! | throwError "thm {n}: no argument {t.bindingName!}"
      out := out.push v
    t := t.bindingBody!
  return mkAppN (mkConst n) out

def nat : Expr := mkConst ``Nat
def vec : Expr := mkApp (mkConst ``Array [0]) nat
def num (n : Nat) : Expr := mkNatLit n
def rflN (n : Nat) : Expr := mkApp2 (mkConst ``Eq.refl [1]) nat (num n)
def rflE (t e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) t e
def rflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
/-- a ≤ b for literals -/
def leP (a b : Nat) : Expr := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (num a) (num b) rflTrue
/-- a < b for literals -/
def ltP (a b : Nat) : Expr := leP (a + 1) b
def mkNatLT (a b : Expr) : Expr := mkApp4 (mkConst ``LT.lt [0]) nat (mkConst ``instLTNat) a b
def mkSize (a : Expr) : Expr := mkApp2 (mkConst ``Array.size [0]) nat a
def mkRd (a i : Expr) : Expr := mkApp2 (mkConst ``rd) a i
def mkPow2 (y : Expr) : Expr :=
  mkApp6 (mkConst ``HPow.hPow [0, 0, 0]) nat nat nat
    (mkApp3 (mkConst ``instHPow [0, 0]) nat nat (mkApp2 (mkConst ``instPowNat [0]) nat (mkConst ``instNatPowNat))) (num 2) y

/-- The value of a closed term of type Nat. -/
def closed? (e : Expr) : MetaM (Option Nat) := do
  if let some n := e.nat? then return some n
  if let some n := e.rawNatLit? then return some n
  if e.hasFVar || e.hasMVar || e.hasLooseBVars then return none
  if let some n ← (evalNat e).run then return some n
  try
    let v ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
    if let some n := v.rawNatLit? then return some n
    if v.isConstOf ``Nat.zero then return some 0
    return v.nat?
  catch _ => return none

abbrev Facts := Array (Expr × Expr)
/-- New goals, and the facts drawn from each hypothesis. -/
structure Refs where
  side : IO.Ref (Array MVarId)
  seen : IO.Ref (Std.HashMap FVarId (Expr × Facts))
def Refs.new : BaseIO Refs := return ⟨← IO.mkRef #[], ← IO.mkRef {}⟩
def Refs.push (r : Refs) (g : MVarId) : BaseIO Unit := r.side.modify (·.push g)

/-- For a hypothesis C a ..., what the theorems C.size and C.bnd say, for C or for what C unfolds to. -/
partial def derived (t p : Expr) (want : List String) (fuel : Nat := 4) : MetaM Facts := do
  let .const C _ := t.getAppFn | return #[]
  if want.isEmpty || fuel = 0 || C.getRoot != `MlDsa || C == ``Names || C == ``Bnd then return #[]
  let mut out := #[]
  let mut rest := []
  for s in want do
    let r ← if (← getEnv).contains (C.str s) then observing? (mkAppM (C.str s) #[← mkExpectedTypeHint p t]) else pure none
    match r with
    | some q =>
      let ty := (← instantiateMVars (← inferType q)).headBeta
      if ty.isAppOfArity ``Eq 3 || ty.isAppOfArity ``Bnd 2 then out := out.push (ty, q) else rest := s :: rest
    | none => rest := s :: rest
  if rest.isEmpty then return out
  let some t' ← unfoldDefinition? t | return out
  return out ++ (← derived t'.headBeta p rest (fuel - 1))

/-- The hypotheses in sight, with conjunctions taken apart. -/
partial def facts (r : Refs) : MetaM Facts := do
  let rec go (t p : Expr) (acc : Facts) : MetaM Facts := do
    let t := t.consumeMData.headBeta
    if t.isAppOfArity ``And 2 then
      let a := t.appFn!.appArg!; let b := t.appArg!
      go b (mkApp3 (mkConst ``And.right) a b p) (← go a (mkApp3 (mkConst ``And.left) a b p) acc)
    else
      let t' ← if t.getAppFn.isConst then whnfR t else pure t
      if t'.isAppOfArity ``And 2 then go t' p acc
      else if t'.isAppOfArity ``Bnd 2 then return acc.push (t', p) else return acc.push (t, p) ++ (← derived t p ["size", "bnd"])
  let mut acc := #[]
  for d in ← getLCtx do
    if d.isAuxDecl then continue
    let t ← instantiateMVars d.type
    match (← r.seen.get)[d.fvarId]? with
    | some (t', fs) => if t == t' then acc := acc ++ fs; continue
    | none => pure ()
    let fs ← if ← isProp t then go t d.toExpr #[] else pure #[]
    r.seen.modify (·.insert d.fvarId (t, fs))
    acc := acc ++ fs
  return acc

def binOf (e : Expr) (n : Name) : Option (Expr × Expr) :=
  if e.isAppOfArity n 6 && e.getArg! 0 == nat then some (e.getArg! 4, e.getArg! 5) else none
def relOf (e : Expr) (n : Name) : Option (Expr × Expr) :=
  if e.isAppOfArity n 4 && e.getArg! 0 == nat then some (e.getArg! 2, e.getArg! 3) else none
def eqOf (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``Eq 3 && e.getArg! 0 == nat then some (e.getArg! 1, e.getArg! 2) else none
def best (a b : Option (Nat × Expr)) : Option (Nat × Expr) :=
  match a, b with
  | some x, some y => if y.1 < x.1 then some y else some x
  | none, y => y
  | x, none => x
/-- A theorem NAME.suffix for a table NAME.data. -/
def tableFact? (A : Expr) (suffix : String) : MetaM (Option (Expr × Expr)) := do
  unless A.isAppOfArity ``Table.data 1 do return none
  let .const T _ := A.appArg! | return none
  let n := T.str suffix
  if (← getEnv).contains n then return some ((← getConstInfo n).type, mkConst n) else return none

mutual
/-- A literal n with a proof of e ≤ n. -/
partial def ub (fs : Facts) (e : Expr) (fuel : Nat := 6) : MetaM (Option (Nat × Expr)) := do
  let e := e.consumeMData
  if let some n ← closed? e then return some (n, ← thm ``ub_lit [(`x, e), (`a, num n), (`h, rflN n)])
  let mut r ← shape e
  if fuel = 0 then return r
  let mut found := false
  for (t, p) in fs do
    if let some (x, y) := relOf t ``LE.le then
      if x == e then if let some (b, q) ← ub fs y (fuel - 1) then
        r := best r (some (b, ← thm ``ub_le [(`x, x), (`y, y), (`b, num b), (`h, p), (`hy, q)])); found := true
    else if let some (x, y) := relOf t ``LT.lt then
      if x == e then if let some (b, q) ← ub fs y (fuel - 1) then
        r := best r (some (b - 1, ← thm ``ub_lt [(`x, x), (`y, y), (`b, num b), (`c, num (b - 1)), (`h, p), (`hy, q), (`hb, rflN (b - 1))]))
        found := true
  unless found && e.isFVar do
    for (t, p) in fs do
      if let some (x, y) := eqOf t then
        if x == e && !y.isFVar then if let some (b, q) ← ub fs y (fuel - 1) then
          r := best r (some (b, ← thm ``ub_eq [(`x, x), (`y, y), (`b, num b), (`h, p), (`hy, q)]))
  return r
where
  two (n : Name) (x y : Expr) (f : Nat → Nat → Nat) : MetaM (Option (Nat × Expr)) := do
    let some (a, p) ← ub fs x fuel | return none
    let some (b, q) ← ub fs y fuel | return none
    return some (f a b, ← thm n [(`x, x), (`y, y), (`a, num a), (`b, num b), (`c, num (f a b)), (`hx, p), (`hy, q), (`h, rflN (f a b))])
  lit2 (n n0 : Name) (x y : Expr) (f : Nat → Nat → Nat) : MetaM (Option (Nat × Expr)) := do
    let some (a, p) ← ub fs x fuel | return none
    match ← closed? y with
    | some b => return some (f a b, ← thm n [(`x, x), (`y, y), (`a, num a), (`b, num b), (`c, num (f a b)), (`hx, p), (`hy, rflN b), (`h, rflN (f a b))])
    | none => return some (a, ← thm n0 [(`x, x), (`y, y), (`a, num a), (`hx, p)])
  bits (n : Name) (x y : Expr) : MetaM (Option (Nat × Expr)) := do
    let some (a, p) ← ub fs x fuel | return none
    let some (b, q) ← ub fs y fuel | return none
    let k := if max a b = 0 then 0 else Nat.log2 (max a b) + 1
    return some (2 ^ k - 1, ← thm n [(`x, x), (`y, y), (`a, num a), (`b, num b), (`c, num (2 ^ k - 1)), (`k, num k), (`hx, p), (`hy, q),
      (`ha, ltP a (2 ^ k)), (`hb, ltP b (2 ^ k)), (`h, rflN (2 ^ k - 1))])
  shape (e : Expr) : MetaM (Option (Nat × Expr)) := do
    if let some (x, y) := binOf e ``HAdd.hAdd then return ← two ``ub_add x y (· + ·)
    if let some (x, y) := binOf e ``HMul.hMul then return ← two ``ub_mul x y (· * ·)
    if let some (x, y) := binOf e ``HSub.hSub then return ← lit2 ``ub_sub ``ub_sub0 x y (· - ·)
    if let some (x, y) := binOf e ``HDiv.hDiv then return ← lit2 ``ub_div ``ub_div0 x y (· / ·)
    if let some (x, y) := binOf e ``HMod.hMod then
      let mut r := none
      if let some (c + 1) ← closed? y then
        r := some (c, ← thm ``ub_mod [(`x, x), (`y, y), (`b, num (c + 1)), (`c, num c), (`hy, rflN (c + 1)), (`h, rflN (c + 1))])
      if let some (a, p) ← ub fs x fuel then r := best r (some (a, ← thm ``ub_mod0 [(`x, x), (`y, y), (`a, num a), (`hx, p)]))
      return r
    if let some (x, y) := binOf e ``HAnd.hAnd then
      let mut r := none
      if let some (a, p) ← ub fs x fuel then r := some (a, ← thm ``ub_andL [(`x, x), (`y, y), (`a, num a), (`hx, p)])
      if let some (b, q) ← ub fs y fuel then r := best r (some (b, ← thm ``ub_andR [(`x, x), (`y, y), (`b, num b), (`hy, q)]))
      return r
    if let some (x, y) := binOf e ``HOr.hOr then return ← bits ``ub_or x y
    if let some (x, y) := binOf e ``HXor.hXor then return ← bits ``ub_xor x y
    if let some (x, y) := binOf e ``HPow.hPow then
      unless x.nat? == some 2 do return none
      let some (b, q) ← ub fs y fuel | return none
      if b > 4096 then return none
      return some (2 ^ b, ← thm ``ub_pow [(`y, y), (`b, num b), (`c, num (2 ^ b)), (`hy, q), (`h, rflN (2 ^ b))])
    if e.isAppOfArity ``bit 2 then return some (1, ← thm ``ub_bit [(`p, e.getArg! 0)] [e.getArg! 1])
    if e.isAppOfArity ``ite 5 && e.getArg! 0 == nat then
      let x := e.getArg! 3; let y := e.getArg! 4
      let some (a, p) ← ub fs x fuel | return none
      let some (b, q) ← ub fs y fuel | return none
      let c := max a b
      return some (c, ← thm ``ub_ite [(`x, x), (`y, y), (`a, num a), (`b, num b), (`c, num c), (`p, e.getArg! 1), (`hx, p), (`hy, q),
        (`ha, leP a c), (`hb, leP b c)] [e.getArg! 2])
    if e.isAppOfArity ``rd 2 then
      let some (c + 1, p) ← bnd fs (e.getArg! 0) fuel | return none
      return some (c, ← thm ``ub_rd [(`x, e.getArg! 1), (`b, num (c + 1)), (`c, num c), (`A, e.getArg! 0), (`h, p), (`hb, rflN (c + 1))])
    if e.isAppOfArity ``enc 2 then
      let some (c + 1) ← closed? (e.getArg! 0) | return none
      return some (c, ← thm ``ub_enc [(`y, e.getArg! 0), (`b, num (c + 1)), (`c, num c), (`z, e.getArg! 1), (`hy, rflN (c + 1)), (`h, rflN (c + 1))])
    if e.isAppOfArity ``rotl 3 then
      let some (a, p) ← ub fs (e.getArg! 1) fuel | return none
      let some L ← closed? (mkApp (mkConst ``W.lim) (e.getArg! 0)) | return none
      unless a < L do return none
      return some (L - 1, ← thm ``ub_rotl [(`x, e.getArg! 1), (`y, e.getArg! 2), (`a, num a), (`c, num (L - 1)), (`w, e.getArg! 0), (`hx, p),
        (`ha, ltP a L), (`h, rflN (L - 1))])
    return none

/-- A literal n with a proof of Bnd A n. -/
partial def bnd (fs : Facts) (A : Expr) (fuel : Nat := 6) : MetaM (Option (Nat × Expr)) := do
  let A := A.consumeMData
  let mut r := none
  let fs' := match ← tableFact? A "bnd" with | some f => fs.push f | none => fs
  for (t, p) in fs' do
    if t.isAppOfArity ``Bnd 2 && t.getArg! 0 == A then
      if let some b ← closed? (t.getArg! 1) then
        r := best r (some (b, ← thm ``bnd_cast [(`x, t.getArg! 1), (`b, num b), (`A, A), (`h, p), (`hx, rflN b)]))
  if r.isSome then return r
  if A.isAppOfArity ``wr 3 then
    let some (a, p) ← bnd fs (A.getArg! 0) fuel | return none
    let some (b, q) ← ub fs (A.getArg! 2) fuel | return none
    let c := max a (b + 1)
    return some (c, ← thm ``bnd_wr [(`x, A.getArg! 2), (`a, num a), (`b, num b), (`c, num c), (`A, A.getArg! 0), (`i, A.getArg! 1), (`h, p),
      (`hx, q), (`ha, leP a c), (`hb, ltP b c)])
  if A.isAppOfArity ``splice 3 then
    let some (a, p) ← bnd fs (A.getArg! 0) fuel | return none
    let some (b, q) ← bnd fs (A.getArg! 2) fuel | return none
    let c := max a b
    return some (c, ← thm ``bnd_splice [(`a, num a), (`b, num b), (`c, num c), (`A, A.getArg! 0), (`B, A.getArg! 2), (`o, A.getArg! 1),
      (`h, p), (`h', q), (`ha, leP a c), (`hb, leP b c)])
  if A.isAppOfArity ``slice 3 then
    let some (a, p) ← bnd fs (A.getArg! 0) fuel | return none
    return some (a, ← thm ``bnd_slice [(`a, num a), (`A, A.getArg! 0), (`o, A.getArg! 1), (`n, A.getArg! 2), (`h, p)])
  if A.isAppOfArity ``zeros 1 then return some (1, ← thm ``bnd_zeros [(`n, A.getArg! 0)])
  if A.isFVar && fuel > 0 then
    for (t, p) in fs do
      if t.isAppOfArity ``Eq 3 && t.getArg! 1 == A then
        if let some (a, q) ← bnd fs (t.getArg! 2) (fuel - 1) then
          return some (a, ← thm ``bnd_eq [(`a, num a), (`A, A), (`B, t.getArg! 2), (`h, q), (`e, p)])
  return none
end

end MlDsa.Vc
