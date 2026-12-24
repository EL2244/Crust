import Pingo.Statement.Exact

/-! # Pingo: the key check in integers (lemma I)

A signer derives `κ` from its rest by the program `Shape`, once for each active set. The rest is `x̂/D` with integers `x̂`. The
program computes `Γ` at the roots of `X²⁵⁶ + 1` from a table of rounded cosines, sets a goal for `κ` at each root, goes back to
coefficients, raises the constant one until each goal is met, and tests the first inequality of the key check in exact
integers. This test passes exactly if the part passes the key check in real arithmetic (`Shaped`). A part
that passes has room for the pad at each admissible challenge, and its coefficients meet the row of `κ` in the table of
entries (`Room`).

**Model.** Lines 1 to 4 of the program as the proof prints it, on unbounded integers, where `/` rounds down. The specification
numbers the lines otherwise and has narrower tests before line 4, which refuse more. The cosines and the two constants of line 2 are exact roundings of real
numbers, and no claim of this folder ties
them to printed tables or to words of a fixed width. The step from the test of line 4 to the real check reads no
other test, so it also serves such a program. Lines 5 and 6, which prepare the nonce and have no test, are
left out. How often a deal passes is bounded in the folder `Rate`. The dealers in the claims on forgery take any rule for `κ` and deal until the
real check passes, and `Ramp/Statement/Table` makes this program their rule on ten rows and `Ramp/Statement/Cover` on two more.

**Premises.** `B ≤ 0.17` and variances that make the reserve `ω²` less than 1 (`Wide`), which each row meets, and `D > 0`. -/
noncomputable section
namespace Pingo.Squares
open Finset Common Coin Relation

/-- `C_j = ⌊2¹²⁰ cos(π j/256)⌉`. -/
def cosine (j : ℕ) : ℤ := round (2 ^ 120 * Real.cos (Real.pi * j / 256))

/-- `Roots(a)`: the values of a self-adjoint element at 128 roots, with 120 more bits. -/
def atRoots (a : Fin 128 → ℤ) (k : Fin 128) : ℤ := 2 * ∑ t, a t * cosine ((2 * k + 1) * t) - 2 ^ 120 * a 0

/-- `Back(a)`: the coefficients from the values, with 127 more bits. -/
def fromRoots (a : Fin 128 → ℤ) (t : Fin 128) : ℤ := ∑ k, a k * cosine ((2 * k + 1) * t)

/-- The variances `V₁` and `V₂`, as integers. -/
def variance (r : Row) (second : Bool) : ℤ :=
  if second then (r.dev2 ^ 2 / r.active : ℕ) - 5592406 else (r.dev1 ^ 2 / r.active : ℕ)

/-- `ω²`. -/
def reserve (r : Row) : ℝ := max (1200 ^ 2 / variance r true) (32 * 1183 ^ 2 / variance r false)

/-- The variances make `ω² < 1`. -/
def Wide (r : Row) : Prop := 1200 ^ 2 < variance r true ∧ 32 * 1183 ^ 2 < variance r false

section Program
variable (r : Row) (x : Fin 11 → Fin 256 → ℤ) (D : ℤ)

/-- `S_p`, the sum of `x̂_j x̂_j*` over the five polynomials of the first part or the six of the second. -/
def energy (second : Bool) (t : Fin 256) : ℤ := ∑ j with decide (5 ≤ j.val) = second, spin (x j) (adjoint (x j)) t

/-- `F`, the coefficients of `Γ` at 120 bits. -/
def load (t : Fin 128) : ℤ := ∑ p, 2 ^ 120 * energy x p (t.castLE (by omega)) / (D ^ 2 * variance r p)

/-- Line 2: the goal for `κ` at a root, at 32 bits. -/
def goal (k : Fin 128) : ℤ :=
  max (isqrt (max (atRoots (load r x D) k / 2 ^ 120 + 512) 0 * ⌈varpi ^ 2 / (1 - reserve r)⌉ / 2 ^ 56) + 1) ⌈2 ^ 22 * varpi⌉

/-- Line 3, first half: the coefficients of the goal. -/
def draft (t : Fin 128) : ℤ := (fromRoots (goal r x D) t + 2 ^ 158) / 2 ^ 159

/-- Line 3, second half: `κ`, with the constant coefficient raised. -/
def shaped (t : Fin 128) : ℤ := draft r x D t + if t = 0 then
  (univ.sup' univ_nonempty (fun k => goal r x D k - atRoots (draft r x D) k / 2 ^ 88) + 2 ^ 32) / 2 ^ 32 else 0

/-- The test of line 4, for `s = κ κ` and `R = B̃² - 49 s₀`. -/
def Spread (κ : Fin 128 → ℤ) : Prop :=
  let s := spin (whole κ) (whole κ)
  0 ≤ r.Bt ^ 2 - 49 * s 0 ∧ 4476 ^ 2 * (∑ t, s t ^ 2 - s 0 ^ 2) ≤ (100 * (r.Bt ^ 2 - 49 * s 0)) ^ 2

open Classical in
/-- `Shape`: `κ`, or nothing if a test fails. -/
def shape : Option (Fin 128 → ℤ) :=
  if (∀ j t, |x j t| ≤ 2 ^ 62) ∧ load r x D 0 ≤ 2 ^ 110 ∧ Spread r (shaped r x D) then some (shaped r x D) else none
end Program

/-- **Each row has `ω² < 1`**, and variances of at most `2⁶⁴`. -/
def RowsWide : Prop := ∀ r ∈ rows, Wide r ∧ ∀ p, variance r p ≤ 2 ^ 64

/-- **Lemma I, from the program to the key check.** The test of line 4 passes exactly if the part with the rest `x̂/D` and the
computed `κ` has `κ(ζ) ≥ 2⁻¹⁰` and `κ(ζ)² ≥ Γ(ζ)/(1 - ω²)` at each root and meets the first inequality. So a part with the `κ` that `Shape`
returns passes. For `D ≤ 2³²` and variances up to `2⁶⁴` the two tests of line 1 refuse nothing that line 4 passes. The computed `κ`
reads `x̂/D` alone, and not its scale. -/
def Shaped : Prop := ∀ (r : Row) (x : Fin 11 → Fin 256 → ℤ) (D : ℤ) (share : Vec 5 Fq), dev r ≤ 0.17 → Wide r → 0 < D →
  (Spread r (shaped r x D) ↔ Part.Passes r ⟨share, fun j t => x j t / D, shaped r x D⟩) ∧
  (∀ κ, shape r x D = some κ → Part.Passes r ⟨share, fun j t => x j t / D, κ⟩) ∧
  (D ≤ 2 ^ 32 → (∀ p, variance r p ≤ 2 ^ 64) → Spread r (shaped r x D) → shape r x D = some (shaped r x D)) ∧
  ∀ m : ℤ, 0 < m → shaped r (fun j t => m * x j t) (m * D) = shaped r x D

/-- **Lemma I, what a passing part gives.** At each root `κ(ζ) ≤ 0.502 B`. At each admissible challenge `‖κ c‖ ≤ B̃`. Each integer
coefficient is at most `B̃/7` in size, which is under `2¹⁸` at `B ≤ 0.17`, and the squares of the 128 coefficients sum to at
most `B̃²/49`. -/
def Room : Prop := ∀ (r : Row) (p : Part), p.Passes r →
  (∀ j, (Glaze.value (p.checked r).kappa j).re ≤ 0.502 * dev r) ∧
  (∀ c, JointTest.Fit c → ∑ k, spin c (whole p.kappa) k ^ 2 ≤ r.Bt ^ 2) ∧
  (∀ t, 7 * |p.kappa t| ≤ r.Bt) ∧ (dev r ≤ 0.17 → ∀ t, |p.kappa t| < 2 ^ (kappaSize + 4)) ∧
  49 * ∑ t, p.kappa t ^ 2 ≤ r.Bt ^ 2

/-- **The test of `proofs/pingo-fixed.md` for an admissible challenge is that of the steering.** For a challenge of 49 signs, the squares
of the coefficients 1 to 127 of `c c*` sum to at most 1,001 exactly if it is admissible. -/
def Admits : Prop := ∀ c : Fin 256 → ℤ, ∑ k, c k ^ 2 = 49 → (∀ k, |c k| ≤ 1) →
  (JointTest.Fit c ↔ ∑ t : Fin 128 with t ≠ 0, spin c (adjoint c) (t.castLE (by omega)) ^ 2 ≤ 1001)

end Pingo.Squares
