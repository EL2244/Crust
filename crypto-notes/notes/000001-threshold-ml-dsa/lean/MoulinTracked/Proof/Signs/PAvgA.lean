import MoulinTracked.Proof.Signs.PDefs

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J]
variable {Y : Layout ι J} {Ξ : Type} [Fintype Ξ]
variable {𝔄 : Type} [Fintype 𝔄] [MeasurableSpace 𝔄]

lemma sum_prod {β : Type} [Fintype β] [DecidableEq β] (f : β → 𝔄 → ℝ) :
    ∑ Av : β → 𝔄, ∏ B, f B (Av B) = ∏ B, ∑ x, f B x := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma sum_marg {β : Type} [Fintype β] [DecidableEq β] (W : PSrc 𝔄 Ξ ι) (g : 𝔄 → ℝ) (B : β) :
    ∑ Av : β → 𝔄, (∏ B', W.u (Av B')) * g (Av B) = ∑ x, W.u x * g x := by
  have e : ∀ Av : β → 𝔄, (∏ B', W.u (Av B')) * g (Av B) =
      ∏ B', (W.u (Av B') * if B' = B then g (Av B') else 1) := fun Av => by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' univ B (fun B' => g (Av B'))]
    simp
  simp only [e]
  have h2 := sum_prod (β := β) (fun B'' x => W.u x * if B'' = B then g x else 1)
  rw [h2, ← Finset.mul_prod_erase _ _ (mem_univ B)]
  simp only [if_pos]
  rw [prod_eq_one fun B' hB' => by simp [if_neg (ne_of_mem_erase hB'), W.sum_u]]
  ring

lemma holder_w {κ : Type} [Fintype κ] (w X Y : κ → ℝ≥0∞) {a : ℝ} (ha : 1 < a) :
    ∑ k, w k * (X k ^ (1 / a) * Y k ^ ((a - 1) / a)) ≤
      (∑ k, w k * X k) ^ (1 / a) * (∑ k, w k * Y k) ^ ((a - 1) / a) := by
  have ha0 : 0 < a := by linarith
  have hc : a.HolderConjugate (a / (a - 1)) := Real.HolderConjugate.conjExponent ha
  have e1 : 1 / a + (a - 1) / a = 1 := by field_simp; ring
  have e2 : ∀ k, w k * (X k ^ (1 / a) * Y k ^ ((a - 1) / a)) =
      (w k * X k) ^ (1 / a) * (w k * Y k) ^ ((a - 1) / a) := fun k => by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.mul_rpow_of_nonneg _ _ (by
      have : (0 : ℝ) ≤ a - 1 := by linarith
      positivity)]
    have h1 : (0 : ℝ) ≤ 1 / a := by positivity
    have h2 : (0 : ℝ) ≤ (a - 1) / a := div_nonneg (by linarith) ha0.le
    have : w k = w k ^ (1 / a) * w k ^ ((a - 1) / a) := by
      rw [← ENNReal.rpow_add_of_nonneg (x := w k) (1 / a) ((a - 1) / a) h1 h2, e1, ENNReal.rpow_one]
    conv_lhs => rw [this]
    ring
  simp only [e2]
  refine (ENNReal.inner_le_Lp_mul_Lq univ _ _ hc).trans (le_of_eq ?_)
  have f1 : ∀ k, ((w k * X k) ^ (1 / a)) ^ a = w k * X k := fun k => by
    rw [← ENNReal.rpow_mul, one_div_mul_cancel ha0.ne', ENNReal.rpow_one]
  have f2 : ∀ k, ((w k * Y k) ^ ((a - 1) / a)) ^ (a / (a - 1)) = w k * Y k := fun k => by
    rw [← ENNReal.rpow_mul]
    have : (a - 1) / a * (a / (a - 1)) = 1 := by
      have : a - 1 ≠ 0 := by linarith
      field_simp
    rw [this, ENNReal.rpow_one]
  simp only [f1, f2]
  congr 2
  field_simp

end MoulinTracked.Proof.Signs
