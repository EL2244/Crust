import Mathlib

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

namespace Mldsa.LawG.Ad.XL

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {J : Type} [Fintype J] [DecidableEq J]

lemma prod_le_pow_mul {f g : J → ℝ} {k : ℝ} (hf : ∀ j, 0 ≤ f j) (h : ∀ j, f j ≤ k * g j) :
    ∏ j, f j ≤ k ^ Fintype.card J * ∏ j, g j := by
  calc ∏ j, f j ≤ ∏ j, (k * g j) := prod_le_prod₀ (fun j _ => hf j) (fun j _ => h j)
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]

lemma pow_mul_le_prod {f g : J → ℝ} {k : ℝ} (h0 : ∀ j, 0 ≤ k * g j) (h : ∀ j, k * g j ≤ f j) :
    k ^ Fintype.card J * ∏ j, g j ≤ ∏ j, f j := by
  calc k ^ Fintype.card J * ∏ j, g j = ∏ j, (k * g j) := by
        rw [prod_mul_distrib, prod_const, card_univ]
    _ ≤ _ := prod_le_prod₀ (fun j _ => h0 j) (fun j _ => h j)

end Mldsa.LawG.Ad.XL
