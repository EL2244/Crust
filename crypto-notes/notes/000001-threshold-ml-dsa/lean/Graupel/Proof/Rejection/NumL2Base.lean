import Graupel.Proof.Rejection.NumSpec
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped Nat ENNReal NNReal

namespace Mldsa.LawG.Num

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem n2_nonneg (g : (ι → ℝ) → ℝ) : 0 ≤ n2 g := Real.sqrt_nonneg _

theorem n2_eq {g : (ι → ℝ) → ℝ} (hg : MemLp g 2 (gaussian ι)) : n2 g = (eLpNorm g 2 (gaussian ι)).toReal := by
  rw [hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num), ENNReal.toReal_ofReal (by positivity)]
  unfold n2
  rw [Real.sqrt_eq_rpow]
  simp

theorem n2_sum_le {α : Type} (s : Finset α) (f : α → (ι → ℝ) → ℝ) (hf : ∀ a ∈ s, MemLp (f a) 2 (gaussian ι)) :
    n2 (fun y => ∑ a ∈ s, f a y) ≤ ∑ a ∈ s, n2 (f a) := by
  have e : (fun y => ∑ a ∈ s, f a y) = ∑ a ∈ s, f a := by ext y; simp
  rw [e, n2_eq (memLp_finset_sum' s hf), sum_congr rfl fun a ha => n2_eq (hf a ha),
    ← ENNReal.toReal_sum fun a ha => (hf a ha).eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun a ha => (hf a ha).eLpNorm_ne_top)
    (eLpNorm_sum_le (by norm_num))

end Mldsa.LawG.Num
