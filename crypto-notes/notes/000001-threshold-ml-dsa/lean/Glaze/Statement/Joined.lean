import Glaze.Statement.KeyCheck
import Glaze.Statement.CombTable
import Glaze.Statement.Chain

/-! # Glaze: one attempt on the comb in use, from the key check

The lemmas on one attempt, joined for the integer comb at `D₀ = 0.016`, so that no premise on the ripple, on the shift of a
response or on convexity is left. The model is that of `Statement/Attempt`: real nonces, uncut latents and real scores. -/
noncomputable section
namespace Glaze
open MeasureTheory Real

/-- **The ripple's part of the price of a release** (the cut of the radius adds `3 h 2⁻⁷⁷` in `proofs/glaze.md`). Let `h ≥ 1` honest signers hold rests that
pass the key check at `D₀ = 0.016`, and let their
challenges be admissible. Then the joint measure of their nonces and `v_H` has a density `f(v) Ξ(y, v)` against `𝒬` and the
length on the line, where `f` is a density of `v_H`, and for each `v` and each order `2 ≤ α' ≤ 2²⁸` the mean of `Ξ^{α'}` under `𝒬`
is at most `e^{0.51 α'² 2⁻⁸¹}`. -/
def CheckedRelease : Prop := ∀ (h r : ℕ) (R : Fin h → Checked r) (c : Fin h → Elt) (τ A r₁ : ℝ), 0 < h →
  (∀ i, (R i).InRange ∧ (R i).Passes τ A 0.016 ∧ Admissible τ A (c i)) →
  ∃ (f : ℝ → ℝ) (Ξ : (Fin h → Vec (r * 256)) × ℝ → ℝ), Measurable f ∧ Measurable Ξ ∧ (∀ p, 0 ≤ Ξ p) ∧
    joint combTable (fun i => (R i).party (c i)) r₁ =
      ((ideal fun i => (R i).party (c i)).prod volume).withDensity (fun p => ENNReal.ofReal (f p.2 * Ξ p)) ∧
    (joint combTable (fun i => (R i).party (c i)) r₁).map Prod.snd = volume.withDensity (fun v => ENNReal.ofReal (f v)) ∧
    ∀ v α : ℝ, 2 ≤ α → α ≤ 2 ^ 28 → Integrable (fun y => Ξ (y, v) ^ α) (ideal fun i => (R i).party (c i)) ∧
      ∫ y, Ξ (y, v) ^ α ∂(ideal fun i => (R i).party (c i)) ≤ exp (0.51 * α ^ 2 * (2 : ℝ)⁻¹ ^ 81)

/-- **`δ` is convex on the comb in use**, for every level and every deviation `s ≥ 0.032` of the honest scores. All rows of `proofs/glaze.md`, the larger and
smaller ones among them, have `s ≥ B ≥ 0.035`. Several variants have a smaller `B`, some of them under `0.032`. -/
def CombConvex : Prop := ∀ s Λ : ℝ, 0.032 ≤ s → ConvexOn ℝ Set.univ (lackLow 128 combTable s Λ)

end Glaze
