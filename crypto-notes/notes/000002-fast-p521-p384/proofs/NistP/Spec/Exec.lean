import NistP.Spec.Params

/-!
# The group law on pairs of numbers

A computable model of the curve group, over `Nat`, that needs no library beyond Lean's core.
`NistP.Spec.ExecThm` proves that it is the group of `NistP.Spec.Curve`.

* `Params.add`, `Params.neg`, `Params.mul`: the complete affine group law; a specification that runs.
* `Jac`, `isMul`, `isAdd`: checks without inversion, meant for evaluation by the
  kernel. They certify orders of points, primes and precomputed tables.
-/
namespace NistP

/-! ## Modular powers and inverses -/

/-- Evaluates `x` before `k` is entered. It is the identity (`seq_eq`); it keeps the kernel, which
evaluates lazily, from building long chains of suspended computations. -/
@[inline] def seq {α : Type} (x : Nat) (k : Nat → α) : α :=
  match x with
  | 0 => k 0
  | n + 1 => k (Nat.succ n)

theorem seq_eq {α : Type} (x : Nat) (k : Nat → α) : seq x k = k x := by
  cases x <;> rfl

/-- Left-to-right square and multiply over the bits of `e` below position `i`. -/
def powModAux (m a e : Nat) : Nat → Nat → Nat
  | 0, r => r
  | i + 1, r =>
    seq (cond (Nat.beq (e >>> i % 2) 1) (r * r * a % m) (r * r % m)) fun r' => powModAux m a e i r'

/-- `a ^ e % m`. -/
def powMod (a e m : Nat) : Nat := powModAux m a e (e.log2 + 1) (1 % m)

/-- The inverse of `a` modulo a prime `m > 2`, and `0` if `m` divides `a`. -/
def invMod (a m : Nat) : Nat := powMod a (m - 2) m

/-! ## The complete affine group law -/

/-- A point: `none` is the point at infinity, `some (x, y)` has coordinates below `p`. -/
abbrev EPoint := Option (Nat × Nat)

namespace Params
variable (c : Params)

/-- The base point. -/
def g : EPoint := some (c.gx, c.gy)

/-- The coordinates are reduced and satisfy `y^2 = x^3 - 3x + b`. -/
def onCurve (x y : Nat) : Bool :=
  x < c.p && y < c.p && (y * y + 3 * x) % c.p == (x * x * x + c.b) % c.p

def neg : EPoint → EPoint
  | none => none
  | some (x, y) => some (x, (c.p - y) % c.p)

/-- The third point on the line of slope `l` through `(x₁, y₁)` and `(x₂, _)`, negated. -/
def ofSlope (l x₁ y₁ x₂ : Nat) : EPoint :=
  seq ((l * l + (c.p - x₁) + (c.p - x₂)) % c.p) fun x₃ =>
  seq ((l * (x₁ + (c.p - x₃)) + (c.p - y₁)) % c.p) fun y₃ => some (x₃, y₃)

def add : EPoint → EPoint → EPoint
  | none, Q => Q
  | P, none => P
  | some (x₁, y₁), some (x₂, y₂) =>
    if x₁ = x₂ then
      if (y₁ + y₂) % c.p = 0 then none
      else seq ((3 * x₁ * x₁ + (c.p - 3)) * invMod (2 * y₁) c.p % c.p) fun l =>
        c.ofSlope l x₁ y₁ x₁
    else seq ((y₁ + (c.p - y₂)) * invMod (x₁ + (c.p - x₂)) c.p % c.p) fun l =>
      c.ofSlope l x₁ y₁ x₂

/-- Left-to-right double and add over the bits of `k` below position `i`. -/
def mulAux (k : Nat) (P : EPoint) : Nat → EPoint → EPoint
  | 0, R => R
  | i + 1, R =>
    cond (Nat.beq (k >>> i % 2) 1)
      (mulAux k P i (c.add (c.add R R) P)) (mulAux k P i (c.add R R))

/-- `k P`. -/
def mul (k : Nat) (P : EPoint) : EPoint := c.mulAux k P (k.log2 + 1) none

end Params

/-! ## Checks without inversion

These checks are sound, not complete: they accept only if the statement holds, and may refuse true
statements in exceptional cases. For `Jac`, `isMul` and `isMulFinite` the modulus `m` need not be prime:
the statement then holds modulo each prime factor of `m`. `isAdd` is for a prime.
The curve is `y^2 = x^3 + a x + b`; `b` does not enter the formulas.
A difference `u - v` is computed as `u + (m - 1) v`; the argument `c` is `m - 1`. -/

/-- Jacobian coordinates: `(X, Y, Z)` stands for `(X / Z^2, Y / Z^3)`. The formulas below are the
incomplete ones. An exceptional case makes `Z` zero, and `Z` then stays zero, so one test at the
end covers every step. -/
structure Jac where
  X : Nat
  Y : Nat
  Z : Nat

namespace Jac

/-- Doubling, passed on to `k`. -/
@[inline] def dbl {α : Type} (m c a X Y Z : Nat) (k : Nat → Nat → Nat → α) : α :=
  seq (Y * Y % m) fun YY =>
  seq (4 * X * YY % m) fun S =>
  seq ((3 * X * X + a * (Z * Z % m * Z * Z)) % m) fun M =>
  seq ((M * M + 2 * c * S) % m) fun X₃ =>
  seq ((M * (S + c * X₃) + 8 * c * YY * YY) % m) fun Y₃ =>
  seq (2 * Y * Z % m) fun Z₃ => k X₃ Y₃ Z₃

/-- Addition of the affine point `(x, y)`, passed on to `k`. -/
@[inline] def addAff {α : Type} (m c x y X Y Z : Nat) (k : Nat → Nat → Nat → α) : α :=
  seq (Z * Z % m) fun ZZ =>
  seq ((x * ZZ + c * X) % m) fun H =>
  seq ((y * ZZ * Z + c * Y) % m) fun R =>
  seq (H * H % m) fun HH =>
  seq ((R * R + c * (HH * (H + 2 * X))) % m) fun X₃ =>
  seq ((R * (X * HH + c * X₃) + c * (Y * HH * H)) % m) fun Y₃ =>
  seq (Z * H % m) fun Z₃ => k X₃ Y₃ Z₃

/-- Left-to-right double and add over the bits of `k` below position `i`. -/
def mulAux (m c a x y k : Nat) : Nat → Nat → Nat → Nat → Jac
  | 0, X, Y, Z => ⟨X, Y, Z⟩
  | i + 1, X, Y, Z =>
    dbl m c a X Y Z fun X Y Z =>
      cond (Nat.beq (k >>> i % 2) 1)
        (addAff m c x y X Y Z fun X Y Z => mulAux m c a x y k i X Y Z)
        (mulAux m c a x y k i X Y Z)

/-- `k (x, y)` for `k ≥ 1`. -/
def mul (m a k x y : Nat) : Jac := seq (m - 1) fun c => mulAux m c a x y k k.log2 x y 1

end Jac

/-- Accepts only if `(x', y') = k (x, y)` modulo every prime factor of `m`. -/
def isMul (m a k x y x' y' : Nat) : Bool :=
  match Jac.mul m a k x y with
  | ⟨X, Y, Z⟩ =>
    Nat.blt 0 k && Nat.blt 0 m && Nat.beq (Nat.gcd Z m) 1 &&
      Nat.beq (x' * Z * Z % m) (X % m) && Nat.beq (y' * Z * Z * Z % m) (Y % m)

/-- Accepts only if `k (x, y)` is a finite point modulo every prime factor of `m`. -/
def isMulFinite (m a k x y : Nat) : Bool :=
  Nat.blt 0 k && Nat.blt 0 m && Nat.beq (Nat.gcd (Jac.mul m a k x y).Z m) 1

/-- `(x₃, y₃) = (x₁, y₁) + (x₂, y₂)` with `x₁ ≠ x₂`, modulo a prime `p`; `c` is `p - 1`.
No slope is needed: both equations are multiplied by powers of `x₁ - x₂`. -/
def isAdd (p c x₁ y₁ x₂ y₂ x₃ y₃ : Nat) : Bool :=
  seq ((x₁ + c * x₂) % p) fun d => seq ((y₁ + c * y₂) % p) fun e =>
    !Nat.beq d 0 && Nat.beq ((x₁ + x₂ + x₃) * d * d % p) (e * e % p) &&
      Nat.beq ((y₁ + y₃) * d % p) (e * (x₁ + c * x₃) % p)

namespace Params
variable (c : Params)

/-- Accepts only if `Q = k P` on the curve, for `k ≥ 1` and finite points. -/
def isMul (k : Nat) (P Q : Nat × Nat) : Bool :=
  NistP.isMul c.p (c.p - 3) k P.1 P.2 Q.1 Q.2

/-- Both coordinates of every entry are below `p`. -/
def reduced (l : List (Nat × Nat)) : Bool := l.all fun P => Nat.blt P.1 c.p && Nat.blt P.2 c.p

end Params
end NistP
