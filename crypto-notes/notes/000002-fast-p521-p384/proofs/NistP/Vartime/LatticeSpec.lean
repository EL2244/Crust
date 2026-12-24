import NistP.Protocol.LargeQuotient
import NistP.Cert.Shell.HalfMath
/-! # What the lattice reduction and the set-up of the half-size numbers return -/
namespace NistP.Vartime
open Isa NistP.Shell

/-- The proposal passes its check for the challenge `e`, `v` and `u v` are short, `u` and `v` are not both even, `u` is below `2 ^ (l + 1)` unless
`e` has a large quotient and is 27 bits shorter than `n` in any case, and the pair is in lowest terms. -/
def Hint.Found (C : Curve) (l e : ℕ) (p : Hint) : Prop :=
  p.Good (e : C.S) ∧ p.v * 2 ^ l < 8 * C.n ∧ p.u * p.v ≤ 10 * C.n ∧ (p.u % 2 = 1 ∨ p.v % 2 = 1) ∧
  (¬ LargeQuotient C.n e l (2 ^ 27) → p.u < 2 ^ (l + 1)) ∧ 2 ^ 27 * p.u ≤ C.n ∧ p.u.Coprime p.v

/-- Arguments and results: `a, b` of `w` words and `s, t` of `h` words. From `(n, 0)` and `(e, 1)` to `(b, t) = (u, ±v)`. -/
def LatticeRel (C : Curve) (l w h : ℕ) (x y : List W) : Prop :=
  wv (sub x 0 w) = C.n → wv (sub x w w) < C.n → wv (sub x (2 * w) h) = 0 → wv (sub x (2 * w + h) h) = 1 →
  ∃ p : Hint, p.Found C l (wv (sub x w w)) ∧ wv (sub y w w) = p.u ∧ (wv (sub y (2 * w + h) h) : ℤ) = p.sign * p.v % 2 ^ (64 * h)

/-- Argument: `e`. Results: `u`, `v`, the mask of the sign and the mask of success, which is set. -/
def ShortPairRel (C : Curve) (l w : ℕ) (x y : List W) : Prop := wv (sub x 0 w) < C.n →
  word y (2 * w + 1) = -1 ∧
  ∃ p : Hint, p.Found C l (wv (sub x 0 w)) ∧ wv (sub y 0 w) = p.u ∧ wv (sub y w w) = p.v ∧ word y (2 * w) = mask p.minus

/-- The four rows, each with the two words behind it, hold the numbers of `x`; the number for `G` is cut at the place `h`. -/
def HalfRows {C : Curve} (c : SlotParams) (h : ℕ) (k : List W) (signs : W) (x : Setup C) : Prop :=
  signOf signs 0 * wv (sub k 0 (c.W + 2)) = x.k₀ ∧ signOf signs 1 * wv (sub k c.stride (c.W + 2)) = x.k₁ ∧ signs.toNat < 4 ∧
  wv (sub k (2 * c.stride) (c.W + 2)) = x.t.val % 2 ^ h ∧ wv (sub k (3 * c.stride) (c.W + 2)) = x.t.val / 2 ^ h

/-- Arguments: `s`, `e`. Results: the rows, the signs and the mask of success, which is set. -/
def HalfScalarsRel (C : Curve) (c : SlotParams) (l h : ℕ) (x y : List W) : Prop := wv (sub x 0 c.W) < C.n → wv (sub x c.W c.W) < C.n →
  word y (4 * c.stride + 1) = -1 ∧ ∃ p : Hint, p.Found C l (wv (sub x c.W c.W)) ∧
    ∀ A R : C.Point, HalfRows c h y (word y (4 * c.stride)) (plainSetup p (wv (sub x 0 c.W)) (wv (sub x c.W c.W)) A R)

/-- Arguments: `s`, `e`, `A`, `R`. Results: the rows, the signs, the target and the mask of success, which is set. -/
def HalfScalarsOddRel (C : Curve) (c : SlotParams) (l h : ℕ) (Aff Tight : List W → List W → C.Point → Prop) (x y : List W) : Prop :=
  ∀ A R, wv (sub x 0 c.W) < C.n → wv (sub x c.W c.W) < C.n → Aff (sub x (2 * c.W) c.W) (sub x (3 * c.W) c.W) A →
    Aff (sub x (4 * c.W) c.W) (sub x (5 * c.W) c.W) R →
    word y (4 * c.stride + 2 * c.W + 1) = -1 ∧ ∃ p : Hint, p.Found C l (wv (sub x c.W c.W)) ∧
      HalfRows c h y (word y (4 * c.stride)) (oddSetup p (wv (sub x 0 c.W)) (wv (sub x c.W c.W)) A R) ∧
      Tight (sub y (4 * c.stride + 1) c.W) (sub y (4 * c.stride + c.W + 1) c.W) (oddSetup p (wv (sub x 0 c.W)) (wv (sub x c.W c.W)) A R).target

end NistP.Vartime
