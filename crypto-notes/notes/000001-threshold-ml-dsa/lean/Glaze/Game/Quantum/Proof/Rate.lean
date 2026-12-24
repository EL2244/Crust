import Glaze.Game.Quantum.Statement.Summed
/-! # The sum rises with the rate of the key check -/
noncomputable section
namespace Glaze.Game.Quantum

theorem Summed.rate {n : Numbers} {r p s x c e : ℝ} (one : 0 ≤ r) (le : r ≤ n.R) (hc : 0 ≤ c) (h : Summed p s (advantageRoot { n with R := r } x) c e) :
    Summed p s (advantageRoot n x) c e := by
  have z : advantageRoot { n with R := r } x ≤ advantageRoot n x := by
    unfold advantageRoot
    rcases le_total 0 x with k | k
    · exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) k)
    · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) one) k)]; exact Real.sqrt_nonneg _
  have z₀ : 0 ≤ advantageRoot { n with R := r } x := Real.sqrt_nonneg _
  unfold Summed at h ⊢
  refine h.trans ?_
  gcongr

end Glaze.Game.Quantum
