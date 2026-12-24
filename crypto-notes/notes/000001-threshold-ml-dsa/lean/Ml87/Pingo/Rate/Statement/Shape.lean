import Ml87.Pingo.Statement.Design
import Ml87.Pingo.Statement.Base.Keys
/-! # The key check as a program, on ML-DSA-87 (Lemma I of proofs/pingo-fixed.md at the constants of Table 3 in proofs/pingo-87.md)

These are lines 1 to 3 of the program Shape and the test of its line 4, as in `Pingo/Squares/Statement/Shape`, with 7 and 8 polynomials, the variances of a row,
the reserve `ω²` of that table, and 60 and 5,490 in line 4.
`energy` and `Spread` keep the names of the source with these constants. The rest is `x̂/D` with integers `x̂`. The test passes exactly if the part passes the
key check in real arithmetic (`Shaped`), a part that passes has the sizes in `Room`, and the test on a
challenge reads 1,507 in integers (`Admits`).

**Limits.** Those of the source: unbounded integers, where `/` rounds down, exact roundings of the cosines and of the two constants of line 2, none of the narrower tests of the specification, and not lines 5
and 6, which prepare the nonce. -/
noncomputable section
namespace Pingo
open Finset Common Coin Relation

/-- The adjoint `c* = c(X⁻¹)`. -/
def Relation.adjoint (c : Fin 256 → ℤ) (m : Fin 256) : ℤ := if m = 0 then c 0 else -c (-m)
namespace Squares
/-- `C_j = ⌊2¹²⁰ cos(π j/256)⌉`. -/
def cosine (j : ℕ) : ℤ := round (2 ^ 120 * Real.cos (Real.pi * j / 256))
/-- `Roots(a)`: the values of a self-adjoint element at 128 roots, with 120 more bits. -/
def atRoots (a : Fin 128 → ℤ) (k : Fin 128) : ℤ := 2 * ∑ t, a t * cosine ((2 * k + 1) * t) - 2 ^ 120 * a 0
/-- `Back(a)`: the coefficients from the values, with 127 more bits. -/
def fromRoots (a : Fin 128 → ℤ) (t : Fin 128) : ℤ := ∑ k, a k * cosine ((2 * k + 1) * t)
/-- `S_p`, the sum of `x̂_j x̂_j*` over the seven polynomials of the first part or the eight of the second. -/
def energy (x : Fin 15 → Fin 256 → ℤ) (second : Bool) (t : Fin 256) : ℤ := ∑ j with decide (7 ≤ j.val) = second, spin (x j) (adjoint (x j)) t
/-- The test of line 4, for `s = κ κ` and `B̃² - 60 s₀`. -/
def Spread (r : Row) (κ : Fin 128 → ℤ) : Prop :=
  let s := spin (whole κ) (whole κ)
  0 ≤ r.Bt ^ 2 - 60 * s 0 ∧ 5490 ^ 2 * (∑ t, s t ^ 2 - s 0 ^ 2) ≤ (100 * (r.Bt ^ 2 - 60 * s 0)) ^ 2
end Squares
end Pingo

namespace Ml87.Pingo.Rate
open Finset _root_.Pingo Common Coin Relation
open Squares (atRoots fromRoots energy Spread isqrt)
open JointTest (Passes Fit)

/-- The variances `V₁` and `V₂` of a row with its bits, as integers. -/
def variance (r : Row × ℕ) (second : Bool) : ℤ := if second then (variances r.1 r.2).2 else (variances r.1 r.2).1
/-- `ω²`. -/
def reserve (r : Row × ℕ) : ℝ := max (max (960 ^ 2 / variance r true) (32 * 941 ^ 2 / variance r false)) (1 / 99)
section Program
variable (r : Row × ℕ) (x : Fin 15 → Fin 256 → ℤ) (D : ℤ)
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
end Program
/-- The rule for `κ`, for rests on the grid of step `1/D`. -/
def rule (r : Row × ℕ) (D : ℤ) : Shape := fun x => shaped r (fun j t => _root_.round (D * x j t)) D

/-- **Lemma I, first half.** On each row the test of line 4 passes exactly if the part with the rest `x̂/D` and the computed `κ` passes the key check. For `D ≤ 2³²` the two tests of line 1
refuse nothing that it passes. The computed `κ` reads `x̂/D` alone, and not its scale. -/
def Shaped : Prop := ∀ r ∈ rows, ∀ (x : Fin 15 → Fin 256 → ℤ) (D : ℤ) (share : Vec 7 Fq), 0 < D →
  (Spread r.1 (shaped r x D) ↔ Passes (checked r.1 r.2 ⟨share, fun j t => x j t / D, shaped r x D⟩) 60 54.9) ∧
  (D ≤ 2 ^ 32 → Spread r.1 (shaped r x D) → (∀ j t, |x j t| < 2 ^ 62) ∧ load r x D 0 ≤ 2 ^ 110) ∧
  ∀ m : ℤ, 0 < m → shaped r (fun j t => m * x j t) (m * D) = shaped r x D
/-- **Lemma I, what a passing part gives.** At each root `κ(ζ) ≤ 0.454 B`, at each admissible challenge `‖κ c‖ ≤ B̃`, and each integer coefficient is at most `B̃/7` in size. -/
def Room : Prop := ∀ (r : Row) (b : ℕ) (p : Part), Passes (checked r b p) 60 54.9 →
  (∀ j, (Glaze.value (checked r b p).kappa j).re ≤ 0.454 * dev r) ∧ (∀ c, Fit c → ∑ k, spin c (whole p.kappa) k ^ 2 ≤ r.Bt ^ 2) ∧
  ∀ t, 7 * |p.kappa t| ≤ r.Bt
/-- **The test in integers.** A challenge of 60 signs is admissible exactly if the squares of the coefficients 1 to 127 of `c c*` sum to at most 1,507. -/
def Admits : Prop := ∀ c : Fin 256 → ℤ, ∑ k, c k ^ 2 = 60 → (∀ k, |c k| ≤ 1) →
  (Fit c ↔ ∑ t : Fin 128 with t ≠ 0, spin c (adjoint c) (t.castLE (by omega)) ^ 2 ≤ 1507)

end Ml87.Pingo.Rate
