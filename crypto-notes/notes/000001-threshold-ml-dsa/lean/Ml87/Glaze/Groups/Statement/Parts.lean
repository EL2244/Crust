import Ml87.Glaze.Common.Tools.GaussTheta
/-! # Rounded parts with a given sum

A step in the proof of Lemma 2 (a) of proofs/glaze-group-keys.md. `delta 2` is `ϑ = 2 ∑ exp(-8 π² x²)`. -/
noncomputable section
namespace Glaze.Game.Joined.Groups
open Common.Gauss Real

/-- The normal density of variance `v`. -/
def density (v y : ℝ) : ℝ := exp (-y ^ 2 / (2 * v)) / √(2 * π * v)
/-- **The sum over `t` integers of total `s`** of `∏ φ₈(a_i + r_i - x_i)` lies within `(1 ± ϑ)^(t - 1)` of `φ_8t(s + ∑ r_i - ∑ x_i)`. For `x_i = s/t + k_i` this density does not read `s`. -/
def Parts : Prop := ∀ t ≥ 1, ∀ (x r : Fin t → ℝ) (s : ℤ),
  let S := ∑' a : Fin t → ℤ, if ∑ i, a i = s then ∏ i, ENNReal.ofReal (density 8 (a i + r i - x i)) else 0
  let φ := density (8 * t) (s + ∑ i, r i - ∑ i, x i)
  (.ofReal ((1 - delta 2) ^ (t - 1) * φ) ≤ S ∧ S ≤ .ofReal ((1 + delta 2) ^ (t - 1) * φ)) ∧
  ∀ k : Fin t → ℝ, (∀ i, x i = s / t + k i) → φ = density (8 * t) (∑ i, r i - ∑ i, k i)

end Glaze.Game.Joined.Groups
