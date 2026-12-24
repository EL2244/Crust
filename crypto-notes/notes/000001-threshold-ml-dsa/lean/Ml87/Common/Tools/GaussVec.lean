import Common.Laws
import Ml87.Common.Tools.Mean
import Ml87.Common.Tools.GaussMass
import Ml87.Common.Tools.GaussMeasure
-- A copy of `Common.Tools.GaussVec` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Vectors of independent discrete Gaussians -/
noncomputable section
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal

namespace Common.Gauss

lemma ofReal_dpm {s : ℝ} (hs : s ≠ 0) (u : ℝ) (x : ℤ) : ENNReal.ofReal (dpm s u x) = gauss s u x := by
  rw [gauss_apply hs]; rfl

variable {m : ℕ}

/-! ## Pairs -/

theorem mean_indep₂ (p1 p2) (g : Pair → ℝ≥0∞) : mean (indep₂ p1 p2) g =
    mean (each _ p1) fun a => mean (each _ p2) fun b => g (a, b) := by
  simp only [indep₂, mean_bind', mean_pure']

theorem indep₂_apply (p1 p2) (x : Pair) : indep₂ p1 p2 x = (∏ i, p1 i (x.1 i)) * ∏ i, p2 i (x.2 i) := by
  rw [← mean_ind_eq, mean_indep₂, ← each_apply, ← each_apply, ← mean_ind_eq (each _ p1), ← mean_ind_eq (each _ p2),
    ← mean_mul_const]
  refine congrArg _ (funext fun a => ?_)
  rw [← mean_mul]
  exact congrArg _ (funext fun b => by rw [← ind_and]; exact ind_congr Prod.ext_iff)

theorem mean_gauss₂ (s1 s2 : ℝ) (g : Pair → ℝ≥0∞) : mean (gauss₂ s1 s2) g =
    mean (each _ fun _ => gauss s1) fun a => mean (each _ fun _ => gauss s2) fun b => g (a, b) :=
  mean_indep₂ _ _ g

theorem gauss₂_apply (s1 s2 : ℝ) (x : Pair) :
    gauss₂ s1 s2 x = (∏ i, gauss s1 0 (x.1 i)) * ∏ i, gauss s2 0 (x.2 i) := indep₂_apply _ _ x

end Common.Gauss
