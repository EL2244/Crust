import Ml87.Glaze.Common.Hardness
import Ml87.Glaze.Common.Tools.Mean
import Common.Laws
-- A copy of `Common.HintMlwe.Proof.Kernel`, cut to what is used here, with no constant changed.
/-! # Measurability of the Gaussian weight in its centre -/
noncomputable section
namespace Common.HintMlwe
open Classical Finset Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal

variable {α β γ ι κ E E' : Type} {n N : ℕ}

theorem measurable_gauss (s : ℝ) (x : ℤ) : Measurable fun u : ℝ => gauss s u x := by
  let w : ℝ → ℤ → ℝ≥0∞ := fun u x => .ofReal (Real.exp (-(x - u) ^ 2 / (2 * s ^ 2)))
  have hw : ∀ x, Measurable fun u => w u x := fun x => by
    simp only [w]; exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have ht : Measurable fun u => tsum (w u) := Measurable.tsum hw
  have : (fun u : ℝ => gauss s u x) = fun u =>
      if tsum (w u) ≠ 0 ∧ tsum (w u) ≠ ⊤ then w u x * (tsum (w u))⁻¹ else (PMF.pure (0 : ℤ)) x := by
    funext u
    unfold gauss
    simp only
    split
    · rw [PMF.normalize_apply]
    · rfl
  rw [this]
  refine Measurable.ite ?_ ((hw x).mul ht.inv) measurable_const
  exact (ht (measurableSet_singleton 0).compl).inter (ht (measurableSet_singleton ⊤).compl)

end Common.HintMlwe
