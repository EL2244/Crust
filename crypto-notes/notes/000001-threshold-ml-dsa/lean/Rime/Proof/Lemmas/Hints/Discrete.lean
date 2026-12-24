import Rime.Proof.Lemmas.Hints.Base
import Rime.Proof.Lemmas.Hints.Meas

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Classical

set_option linter.unusedSectionVars false

namespace Rime.Lemmas.Hints

attribute [local irreducible] mv

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma lintegral_N_shift {S T : Matrix κ κ ℝ} (hS : S.PosSemidef) (hT : T.PosSemidef) (μ o : E κ)
    {g : E κ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u, ∫⁻ v, g v ∂(N (u + o) T) ∂(N μ S) = ∫⁻ v, g v ∂(N (μ + o) (S + T)) := by
  have h := gauss_sum_map (μ₁ := μ) (μ₂ := o) hS hT (1 : Matrix κ κ ℝ) (1 : Matrix κ κ ℝ)
  simp only [mv_one, transpose_one, Matrix.one_mul, Matrix.mul_one] at h
  rw [← h, lintegral_map hg (by fun_prop), lintegral_prod _ (by fun_prop)]
  congr 1 with u
  rw [← N_map_add, lintegral_map hg (by fun_prop)]

end Rime.Lemmas.Hints
