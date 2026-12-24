import Rejected.Window
open Finset
namespace Rejected.Norm
noncomputable section

theorem sum_even_odd {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ t ∈ range (n + n), f t = ∑ t ∈ range n, f (2 * t) + ∑ t ∈ range n, f (2 * t + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + (n + 1) = (n + n) + 1 + 1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ,
      sum_range_succ, show 2 * n = n + n by omega]
    abel

theorem parallelogram (a b : ℂ) : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

theorem parseval (e : ℕ) (U : ℕ → ℤ) (x : ℂ) (h1 : ‖x‖ = 1) (hx : x ^ 2 ^ e = -1) :
    ∑ s ∈ range (2 ^ e), ‖∑ t ∈ range (2 ^ e), (U t : ℂ) * (x ^ (2 * s + 1)) ^ t‖ ^ 2
      = 2 ^ e * ∑ t ∈ range (2 ^ e), (U t : ℝ) ^ 2 := by
  induction e generalizing U x with
  | zero => simp
  | succ e ih =>
    have h2 : ‖x ^ 2‖ = 1 := by rw [norm_pow, h1, one_pow]
    have hx2 : (x ^ 2) ^ 2 ^ e = -1 := by rw [← pow_mul, ← pow_succ']; exact hx
    have iA := ih (fun t => U (2 * t)) (x ^ 2) h2 hx2
    have iB := ih (fun t => U (2 * t + 1)) (x ^ 2) h2 hx2
    have hsplit : ∀ z : ℂ, ∑ t ∈ range (2 ^ e + 2 ^ e), (U t : ℂ) * z ^ t
        = ∑ t ∈ range (2 ^ e), (U (2 * t) : ℂ) * (z ^ 2) ^ t
          + z * ∑ t ∈ range (2 ^ e), (U (2 * t + 1) : ℂ) * (z ^ 2) ^ t := by
      intro z
      rw [sum_even_odd, mul_sum]
      congr 1
      · exact sum_congr rfl fun t _ => by rw [pow_mul]
      · exact sum_congr rfl fun t _ => by rw [pow_succ, pow_mul]; ring
    have hsh : ∀ s, x ^ (2 * (2 ^ e + s) + 1) = - x ^ (2 * s + 1) := by
      intro s
      have : 2 * (2 ^ e + s) + 1 = 2 ^ (e + 1) + (2 * s + 1) := by rw [pow_succ]; ring
      rw [this, pow_add, hx]; ring
    rw [show 2 ^ (e + 1) = 2 ^ e + 2 ^ e by rw [pow_succ]; ring]
    simp only [hsplit]
    rw [sum_range_add, ← sum_add_distrib, sum_even_odd, pow_succ (2 : ℝ), mul_comm _ (2 : ℝ), mul_assoc, mul_add,
      ← iA, ← iB, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    have h3 : (x ^ (2 * s + 1)) ^ 2 = (x ^ 2) ^ (2 * s + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [hsh, neg_sq, neg_mul, ← sub_eq_add_neg, parallelogram, norm_mul, norm_pow, h1, one_pow, one_mul, h3]
    ring

/-- AM-GM in the form with no roots. -/
theorem amgm' (n : ℕ) (hn : 0 < n) (y : ℕ → ℝ) (hy : ∀ t, 0 ≤ y t) (M : ℝ) (hM : 0 < M)
    (h : ∑ t ∈ range n, y t ≤ n * M) : ∏ t ∈ range n, y t ≤ M ^ n := by
  have h1 : ∏ t ∈ range n, (y t / M) ≤ ∏ t ∈ range n, Real.exp (y t / M - 1) :=
    prod_le_prod₀ (fun t _ => div_nonneg (hy t) hM.le) fun t _ => by
      have := Real.add_one_le_exp (y t / M - 1); linarith
  rw [← Real.exp_sum, prod_div_distrib, prod_const, card_range, sum_sub_distrib, sum_const, card_range,
    ← sum_div] at h1
  have h2 : (∑ t ∈ range n, y t) / M - n • (1 : ℝ) ≤ 0 := by
    rw [nsmul_eq_mul, mul_one, sub_nonpos, div_le_iff₀ hM]; exact h
  have h3 := h1.trans (Real.exp_le_one_iff.2 h2)
  rwa [div_le_one (pow_pos hM n)] at h3

theorem exists_root (e : ℕ) : ∃ x : ℂ, ‖x‖ = 1 ∧ x ^ 2 ^ e = -1 := by
  refine ⟨Complex.exp (Complex.I * ((Real.pi / 2 ^ e : ℝ) : ℂ)), Complex.norm_exp_I_mul_ofReal _, ?_⟩
  rw [← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
  congr 1
  have : (2 : ℂ) ^ e ≠ 0 := pow_ne_zero _ two_ne_zero
  push_cast
  field_simp

end
end Rejected.Norm
