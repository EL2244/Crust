import Lean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.GrindInstances
import Mathlib.Data.Int.Cast.Basic

/-!
# Polynomial identities checked by the kernel

`kring` closes a goal `l = r` in a commutative ring, as `ring` does, by reflection: both sides are read as
expressions of the polynomial library in Lean's core, and the kernel computes and compares their normal forms.
It is much faster than `ring` on the large identities of the generated files. A false identity is refused by the
kernel when the theorem is added; the tactic itself never fails, so it is of no use in `first | kring | ..`.
Nothing is added to what has to be trusted. Proof by reflection for rings: Grégoire and Mahboubi, TPHOLs 2005.
-/
namespace NistP.KRing
open Lean.Grind.CommRing

/-- The value of an expression, with the numerals in the form in which they are written in a goal. -/
noncomputable def value {α : Type*} [CommRing α] (ctx : Lean.RArray α) (e : Expr) : α :=
  Expr.rec
    (fun k => Bool.rec (Bool.rec (Int.cast k) 1 (Int.beq' k 1)) 0 (Int.beq' k 0))
    (fun k => Nat.cast k)
    (fun k => Int.cast k)
    (fun x => ctx.get x)
    (fun _ ih => -ih)
    (fun _ _ a b => a + b)
    (fun _ _ a b => a - b)
    (fun _ _ a b => a * b)
    (fun _ k a => a ^ k)
    e

theorem value_eq {α : Type*} [CommRing α] (ctx : Lean.RArray α) (e : Expr) :
    value ctx e = e.denote ctx := by
  induction e with
  | num k =>
    have h : Expr.denote ctx (.num k) = (k : α) := denoteInt_eq k
    rw [h]
    show Bool.rec (Bool.rec (Int.cast k) 1 (Int.beq' k 1)) 0 (Int.beq' k 0) = (k : α)
    cases h0 : Int.beq' k 0
    · cases h1 : Int.beq' k 1
      · rfl
      · rw [Int.beq'_eq] at h1; subst h1; exact Int.cast_one.symm
    · rw [Int.beq'_eq] at h0; subst h0; exact Int.cast_zero.symm
  | natCast k => rfl
  | intCast k => rfl
  | var x => rfl
  | neg a ih => exact congrArg Neg.neg ih
  | add a b ia ib => exact congrArg₂ (· + ·) ia ib
  | sub a b ia ib => exact congrArg₂ (· - ·) ia ib
  | mul a b ia ib => exact congrArg₂ (· * ·) ia ib
  | pow a k ih => exact congrArg (· ^ k) ih

theorem eq_of_normal_forms {α : Type*} [CommRing α] (ctx : Lean.RArray α) (a b : Expr)
    (h : a.toPoly_k.beq' b.toPoly_k = true) : value ctx a = value ctx b := by
  rw [Poly.beq'_eq, Expr.toPoly_k_eq_toPoly, Expr.toPoly_k_eq_toPoly] at h
  rw [value_eq, value_eq, ← Expr.denote_toPoly, ← Expr.denote_toPoly, h]

open Lean Meta Elab Tactic

structure State where
  atoms : Array Lean.Expr := #[]
  seen : Std.HashMap Lean.Expr Lean.Expr := {}

partial def reify (e : Lean.Expr) : StateM State Lean.Expr := do
  if let some r := (← get).seen[e]? then return r
  let c (n : Name) (xs : Array Lean.Expr) := mkAppN (mkConst (``Lean.Grind.CommRing.Expr ++ n)) xs
  let atom : StateM State Lean.Expr := do
    let i := (← get).atoms.size
    modify fun s => { s with atoms := s.atoms.push e }
    return c `var #[mkRawNatLit i]
  let r ← match e.consumeMData.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b]) => do pure (c `add #[← reify a, ← reify b])
    | (``HSub.hSub, #[_, _, _, _, a, b]) => do pure (c `sub #[← reify a, ← reify b])
    | (``HMul.hMul, #[_, _, _, _, a, b]) => do pure (c `mul #[← reify a, ← reify b])
    | (``Neg.neg, #[_, _, a]) => do pure (c `neg #[← reify a])
    | (``HPow.hPow, #[_, _, _, _, a, k]) =>
      match k.nat? with
      | some k => do pure (c `pow #[← reify a, mkRawNatLit k])
      | none => atom
    | (``OfNat.ofNat, #[_, n, _]) =>
      match n.rawNatLit? with
      | some n => pure (if n < 2 then c `num #[toExpr (n : Int)] else c `natCast #[mkRawNatLit n])
      | none => atom
    | (``Int.cast, #[_, _, k]) => if k.int?.isSome then pure (c `intCast #[k]) else atom
    | _ => atom
  modify fun s => { s with seen := s.seen.insert e r }
  return r

elab "kring" : tactic => withMainContext do
  let g ← getMainGoal
  let some (α, l, r) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "kring: the goal is no equation"
  let u ← getDecLevel α
  let inst ← synthInstance (mkApp (mkConst ``CommRing [u]) α)
  let ((a, b), s) := (do pure (← reify l, ← reify r) : StateM State _).run {}
  let atoms := if s.atoms.isEmpty then #[l] else s.atoms
  let ctx ← if h : 0 < atoms.size then (RArray.ofFn (fun i => atoms[i]) h).toExpr α id else throwError "kring"
  g.assign (mkAppN (mkConst ``eq_of_normal_forms [u]) #[α, inst, ctx, a, b, eagerReflBoolTrue])
  replaceMainGoal []

/-- One term of a linear combination of equations. -/
theorem lin {α : Type*} [CommRing α] {l r a b : α} (c : α) (h : a = b) (k : l - c * (a - b) = r) : l = r := by
  rw [← k, h, sub_self, mul_zero, sub_zero]

/-- `klin c₁ • h₁, c₂ • h₂` proves `l = r` if `l - r` is the sum of the `cᵢ (aᵢ - bᵢ)`, for `hᵢ : aᵢ = bᵢ`. -/
syntax "klin " (term:max " • " term:max),* : tactic
macro_rules
  | `(tactic| klin $[$cs • $hs],*) => do
    let steps ← (cs.zip hs).mapM fun (c, h) => `(tactic| refine NistP.KRing.lin $c $h ?_)
    `(tactic| ($[$steps];*; kring))

/-- `poly(e)` is the term `e`, a polynomial, an equation or a disequation over the ring named `𝔽`, elaborated
directly: the result is what the plain notation gives, without the search for types and instances at each node. -/
syntax "poly(" term ")" : term

open Term in
elab_rules : term
  | `(poly($e)) => do
    let α ← elabTerm (mkIdent `𝔽) none
    let u ← getDecLevel α
    let op (cls fn : Name) : MetaM Lean.Expr := do
      return mkAppN (mkConst fn [u, u, u]) #[α, α, α, ← synthInstance (mkAppN (mkConst cls [u, u, u]) #[α, α, α])]
    let add ← op ``HAdd ``HAdd.hAdd
    let sub ← op ``HSub ``HSub.hSub
    let mul ← op ``HMul ``HMul.hMul
    let neg := mkApp2 (mkConst ``Neg.neg [u]) α (← synthInstance (mkApp (mkConst ``Neg [u]) α))
    let nat := Lean.mkConst ``Nat
    let pow := mkAppN (mkConst ``HPow.hPow [u, 0, u])
      #[α, nat, α, ← synthInstance (mkAppN (mkConst ``HPow [u, 0, u]) #[α, nat, α])]
    let rec go (fuel : Nat) (s : Syntax) : TermElabM Lean.Expr := do
      let fuel + 1 := fuel | throwError "poly: too deep"
      match s with
      | `($a = $b) => return mkApp3 (mkConst ``Eq [u.succ]) α (← go fuel a) (← go fuel b)
      | `($a ≠ $b) => return mkApp3 (mkConst ``Ne [u.succ]) α (← go fuel a) (← go fuel b)
      | `($a + $b) => return mkApp2 add (← go fuel a) (← go fuel b)
      | `($a - $b) => return mkApp2 sub (← go fuel a) (← go fuel b)
      | `($a * $b) => return mkApp2 mul (← go fuel a) (← go fuel b)
      | `($a ^ $k:num) => return mkApp2 pow (← go fuel a) (mkNatLit k.getNat)
      | `(-$a) => return mkApp neg (← go fuel a)
      | `(($a : $t:ident)) => if t.getId == `𝔽 then go fuel a else elabTermEnsuringType s α
      | `(($a)) => go fuel a
      | `($n:num) => mkNumeral α n.getNat
      | _ => elabTermEnsuringType s α
    go 1000000 e

end NistP.KRing
