import Mathlib.Data.List.Basic
import Mathlib.Algebra.Order.Ring.Int
/-! The computable side of the variance certificate for lifts. Only `cert` and the sums are
verified (LiftCheck); the search for a shift is not. -/
namespace Sylvanite.Live.Lift

/-- `k x`, with `x` evaluated first. -/
def force {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun n _ => k n.succ) x

theorem force_eq {α : Type} (x : ℕ) (k : ℕ → α) : force x k = k x := by cases x <;> rfl

/-- Euclid on `(r₀, r₁)` until the remainder is at most `b`; returns its cofactor. -/
def euclid (b : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, s₁ => s₁
  | f + 1, r₀, r₁, s₀, s₁ => bif Nat.ble r₁ b then s₁ else
      force (r₀ % r₁) fun r₂ => force (s₀ + r₀ / r₁ * s₁) fun s₂ => euclid b f r₁ r₂ s₁ s₂

/-- The search for a multiple of `w` whose product with `g` is within `p / 2^bits` of zero; `good` tests the
result. -/
def shrink (p bits g w : ℕ) : ℕ := euclid (p >>> bits) 400 p (w * g % p) 0 1 * w % p

/-- Distance of `x` from the multiples of `p`, for `x < p`. -/
def dist (p x : ℕ) : ℕ := min x (p - x)

/-- A multiplier `g` with a hint for its inverse. -/
structure Pt where
  g : ℕ
  inv : ℕ

/-- The shift `w` moves `a` forward by a small step `A` and the others by far less. -/
def good (p w a : ℕ) (l : List ℕ) : Bool :=
  force (w * a % p) fun A =>
    Nat.ble (A * 2 ^ 28) p && l.all fun g => Nat.blt (dist p (w * g % p) * 2 ^ 28) A

def cert (p : ℕ) (a b : Pt) (c d : ℕ) : Bool :=
  force (shrink p 208 c b.inv) fun w₁ => force (shrink p 104 d w₁) fun w₂ =>
    force (shrink p 28 a.g w₂) fun w =>
      bif Nat.ble (2 * (w * a.g % p)) p then good p w a.g [b.g, c, d]
      else good p (p - w) a.g [b.g, c, d]

/-- 720 times the fourth moment that independent uniform coordinates would have. -/
def m4 (p : ℕ) (a b c d : Pt) : Option ℤ :=
  if a.g = b.g ∧ c.g = d.g then
    if a.g = c.g then some 9 else bif cert p a c c.g c.g then some 5 else none
  else if a.g = c.g ∧ b.g = d.g ∨ a.g = d.g ∧ b.g = c.g then
    bif cert p a b b.g b.g then some 5 else none
  else bif (a.g != b.g && a.g != c.g && a.g != d.g && cert p a c d.g b.g)
      || (b.g != a.g && b.g != c.g && b.g != d.g && cert p b c d.g a.g)
      || (c.g != d.g && cert p c a b.g d.g) || cert p d a b.g c.g
    then some 0 else none

/-- 12 times the second moment. -/
def m2 (p : ℕ) (a b : Pt) : Option ℤ :=
  if a.g = b.g then some 1 else bif cert p a b b.g b.g then some 0 else none

/-- The square of a linear form, as products of two coordinates. -/
def pairs : List (ℤ × Pt) → List (ℤ × Pt × Pt)
  | [] => []
  | t :: l => (t.1 * t.1, t.2, t.2) :: (l.map fun s => (2 * t.1 * s.1, t.2, s.2)) ++ pairs l

/-- `∑ c f(x)` over a weighted list, if every `f x` is defined. -/
def wsum {α : Type} (f : α → Option ℤ) : List (ℤ × α) → Option ℤ
  | [] => some 0
  | t :: l => (f t.2).bind fun v => (wsum f l).map fun s => t.1 * v + s

/-- The term `τ u(x g)`, with `g` replaced by `-g` if that is smaller. -/
def term (p : ℕ) (τ : ℤ) (g i : ℕ) (k : ℤ × Pt → Option ℤ) : Option ℤ :=
  bif Nat.ble (2 * g) p then k (τ, ⟨g, i⟩)
  else force (p - g) fun g' => force (p - i) fun i' => k (-τ, ⟨g', i'⟩)

/-- The terms `τ u(x y^(j + δ))`, evaluated. -/
def terms (p y δ : ℕ) : List (ℤ × ℕ) → (List (ℤ × Pt) → Option ℤ) → Option ℤ
  | [], k => k []
  | t :: l, k => force (y ^ (t.2 + δ) % p) fun g => force (y ^ (1024 - (t.2 + δ)) % p) fun i =>
      term p t.1 g i fun s => terms p y δ l fun r => k (s :: r)

/-- 12 times the mean of `ℓ(x)²`. -/
def mean (p y : ℕ) (T : List (ℤ × ℕ)) : Option ℤ :=
  terms p y 0 T fun L => wsum (fun a => m2 p a.1 a.2) (pairs L)

/-- 720 times the mean of `ℓ(x)² ℓ(x y^δ)²`. -/
def cross (p y : ℕ) (T : List (ℤ × ℕ)) (δ : ℕ) : Option ℤ :=
  terms p y 0 T fun L => terms p y δ T fun L' =>
    wsum (fun a => wsum (fun b => m4 p a.1 a.2 b.1 b.2) (pairs L')) (pairs L)

/-- The sum of `cross` over `lo ≤ δ < lo + n`. -/
def crossSum (p y : ℕ) (T : List (ℤ × ℕ)) (lo n : ℕ) : Option ℤ :=
  wsum (cross p y T) ((List.range' lo n).map (1, ·))

end Sylvanite.Live.Lift
