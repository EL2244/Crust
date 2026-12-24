import Ml87.Glaze.Game.Proof.Plan
import Ml87.Glaze.JointTest.Nonce.Main
import Ml87.Glaze.Steps.Proof.All
-- A copy of `Glaze.Game.Proof.Premises.Defs` at the constants of ML-DSA-87.
/-! # The premises of the core: shared definitions -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

/-- A nonce by its 3,840 coefficients. -/
abbrev Coef := Fin (15 * 256) → ℤ
/-- The distribution of a latent whose radius has the measure `ν`. -/
def spherical (ν : Measure ℝ) : Measure (Vec 257) := (ν.prod (sphereLaw 257)).map fun p => p.1 • p.2
/-- The chi distribution between the two outer ends. -/
def inner : Measure ℝ := (chiLaw 257).restrict (Set.Ico (endAt 0) (endAt 63))
/-- What the lowest and the highest shell have beyond their mass under the chi distribution. -/
def extra : Measure ℝ :=
  ENNReal.ofReal (2⁻¹ ^ 78 / (1 / 32 - 2⁻¹ ^ 78)) • (chiLaw 257).restrict (Set.Ico (endAt 0) (endAt 1)) +
  ENNReal.ofReal (2⁻¹ ^ 78 / (1 / 1024 - 2⁻¹ ^ 78)) • (chiLaw 257).restrict (Set.Ico (endAt 62) (endAt 63))
/-- The mass of a score that reads no key, for a radius with the measure `ν`. -/
def freeMass (B : ℝ) (ν : Measure ℝ) (n : ℤ) : ℝ≥0∞ := ∫⁻ p, dithered (-(p.1 * B * p.2 0) - B ^ 2 / 2) n ∂ν.prod (sphereLaw 257)
/-- The mass of nonce and score, for a latent with the measure `μ`. -/
def massOf (A : Mat) (P : Glaze.Party (15 * 256) 256) (μ : Measure (Vec 257)) (y : Coef) (n : ℤ) : ℝ≥0∞ :=
  ∫⁻ g, nonceLaw (images A) P g y * dithered (P.padded g) n ∂μ
/-- The masses of a sum of independent integers. -/
def sumMass {ι : Type} [Fintype ι] (f : ι → ℤ → ℝ≥0∞) (v : ℤ) : ℝ≥0∞ := ∑' n : ι → ℤ, if ∑ i, n i = v then ∏ i, f i (n i) else 0
/-- Two numbers within the factor `k` of each other. -/
def Within (k a b : ℝ≥0∞) : Prop := a ≤ k * b ∧ b ≤ k * a
/-- The mass that a normal density with mean `m` and variance `V` gives to a point of the grid of scores. -/
def onGrid (m V : ℝ) (n : ℤ) : ℝ≥0∞ := .ofReal (unit * gaussianPDFReal m V.toNNReal (n * unit))
/-- `r₁²` and the variance of the dither. -/
def r2 : ℝ := 2⁻¹ ^ 28
def s2 : ℝ := 2⁻¹ ^ 28 + unit ^ 2 / 12
/-- What the proofs read of an honest signer at an admissible challenge. -/
structure Signer (A : Mat) (B : ℝ) (σ : ℝ × ℝ) (P : Glaze.Party (15 * 256) 256) : Prop where
  honest : Honest (images A) (2⁻¹ ^ 110) P
  len : P.len = B
  gap : 0.0159925 ^ 2 ≤ P.gap
  cov : P.cov = twoWidths σ.1 σ.2
/-- The signer for the rest `x/D` at the challenge `c`. -/
abbrev partyAt (ρ : Row) (x : Pair) (κ : Fin 128 → ℤ) (c : Chal) : Glaze.Party (15 * 256) 256 := (ρ.checked x κ).party fun k => c k

/-! ## The real draws behind an attempt -/
variable {R : Rotation}
/-- Direction and radius, for the indices `j`. -/
def source (w : Twist R) (j : ZMod 32 × ZMod 32) : Measure (Vec 257 × ℝ) :=
  (sphereLaw 257).prod (within (shell (j.1 + w.shift) (j.2 + w.shift')))
def latentOf (w : Twist R) (z : Vec 257 × ℝ) : Vec 257 := z.2 • R.exact w.word z.1
def entryOf (κ : Fin 128 → ℤ) (j : ZMod 32 × ZMod 32) (z : Vec 257 × ℝ) : Entry := ⟨κ, fun t => round (2 ^ 12 * z.1 t), j.1, j.2⟩
def radiusOf (z : Vec 257 × ℝ) : ℤ := round (2 ^ 10 * z.2)
/-- All discrete values of one honest attempt: entry, radius, nonce and score. -/
def drawn (ρ : Row) (A : Mat) (x : Pair) (κ : Fin 128 → ℤ) (w : Twist R) (c : Chal) : PMF (Entry × ℤ × Pair × ℤ) := do
  let p ← listed κ; let r ← committed ρ A x p w; let n ← scored ρ x p.1.κ r.1.2 c
  pure (p.1, r.1.1, r.2, n)

end Glaze.Game.Prem
