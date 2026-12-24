import Mathlib

open MeasureTheory Finset

namespace Mldsa.LawG.Ad

namespace SrcVS

lemma one_add_pow_le' {x : ℝ} {n : ℕ} (hx : 0 ≤ x) (h : n * x ≤ 1) :
    (1 + x) ^ n ≤ 1 + n * x + (n * x) ^ 2 := by
  have h1 : (1 + x) ^ n ≤ Real.exp (n * x) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp x]) n
  have h0 : 0 ≤ (n : ℝ) * x := by positivity
  have h2 := Real.abs_exp_sub_one_sub_id_le (x := n * x) (by rw [abs_of_nonneg h0]; exact h)
  have h3 := (abs_le.1 h2).2
  nlinarith

end SrcVS

end Mldsa.LawG.Ad
