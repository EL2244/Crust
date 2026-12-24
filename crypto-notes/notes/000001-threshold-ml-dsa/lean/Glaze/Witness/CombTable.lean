import Glaze.Proof.CombTable

/-! # The comb's figures: a control

A table of the same size whose entries are evenly spaced in `[0, ln 2)` misses the bound on the ripple by far. -/
noncomputable section
namespace Glaze.Witness
open Finset Real Glaze Glaze.Proof.Table

/-- 128 evenly spaced entries. -/
def evenTable (J : Fin 128) : ℝ := J * (log 2 / 128)

lemma even_coeff : 1 / 768 ≤ ‖coeff evenTable 1‖ := by
  have l := log_two_pos'
  have lc : ((log 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast l.ne'
  set z : ℂ := Complex.exp (((log 2 / 128 : ℝ) : ℂ) * (1 - Complex.I * freq 1)) with hz
  have z128 : z ^ 128 = 2 := by
    rw [hz, ← Complex.exp_nat_mul, show ((128 : ℕ) : ℂ) * (((log 2 / 128 : ℝ) : ℂ) * (1 - Complex.I * freq 1)) =
      (log 2 : ℝ) - 2 * π * Complex.I by
        simp only [freq, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Int.cast_one, Complex.ofReal_one,
          Nat.cast_ofNat]
        field_simp,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, ← Complex.ofReal_exp, exp_log two_pos]
    norm_num
  have nz : ‖z‖ ≤ 2 := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) zero_le_two (n := 128) (by norm_num)
    rw [← norm_pow, z128] at this
    norm_num at this
  have g : (∑ i ∈ range 128, z ^ i) * (z - 1) = 1 := by rw [geom_sum_mul, z128]; norm_num
  have n1 : ‖z - 1‖ ≤ 3 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have low : 1 / 3 ≤ ‖∑ i ∈ range 128, z ^ i‖ := by
    have := congrArg norm g
    rw [norm_mul, norm_one] at this
    nlinarith [norm_nonneg (∑ i ∈ range 128, z ^ i)]
  have s0 := tableSum_zero_pos evenTable (by norm_num)
  have s1 : ∑ J, exp (evenTable J) ≤ 256 := by
    refine (sum_le_card_nsmul _ _ 2 fun J _ => ?_).trans (by simp; norm_num)
    have : (J : ℝ) ≤ 128 := by exact_mod_cast J.2.le
    exact (exp_le_exp.2 (by unfold evenTable; nlinarith)).trans_eq (exp_log two_pos)
  have e : coeff evenTable 1 = (∑ i ∈ range 128, z ^ i) / ((∑ J, exp (evenTable J) : ℝ) : ℂ) := by
    rw [coeff, Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range (fun i => z ^ i)]
    congr 1
    refine sum_congr rfl fun J _ => ?_
    rw [hz, ← Complex.exp_nat_mul, evenTable, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos s0, le_div_iff₀ s0]
  linarith

/-- Control: the evenly spaced table has a ripple above `2⁻¹¹` at `D₀ = 0.016`, and so above `2^{-40.5}`. -/
theorem even_table_fails : 1 / 2 ^ 11 < ripple evenTable 0.016 ∧ (2 : ℝ) ^ (-40.5 : ℝ) < ripple evenTable 0.016 := by
  have r0 : 0 ≤ rate := by unfold rate; positivity
  have r1 : rate < 1 := by unfold rate; norm_num
  have one (k : ℤ) : ‖coeff evenTable k‖ ≤ 1 := by
    have p := tableSum_zero_pos evenTable (by norm_num)
    rw [coeff_eq, tableSum_zero, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p, div_le_one p]
    exact norm_tableSum_le _ _
  set f : ℕ → ℝ := fun k => ‖coeff evenTable (k + 1)‖ * exp (-freq (k + 1) ^ 2 * 0.016 ^ 2 / 2)
  have f0 : ∀ k, 0 ≤ f k := fun k => by positivity
  have s : Summable f := .of_nonneg_of_le f0 (fun k => (mul_le_mul (one _) (damping_le k) (exp_pos _).le zero_le_one).trans
    (by rw [one_mul]; exact pow_le_pow_of_le_one r0 r1.le (by nlinarith))) (summable_geometric_of_lt_one r0 r1)
  have w : 1 / 2 ≤ exp (-freq 1 ^ 2 * 0.016 ^ 2 / 2) := by
    have a : freq 1 ≤ 10 := by
      rw [freq, div_le_iff₀ log_two_pos']; push_cast; linarith [pi_lt_d2, log_two_gt_d9]
    have b : 0 ≤ freq 1 := by rw [freq]; have := log_two_pos'; positivity
    refine le_trans ?_ (add_one_le_exp _)
    nlinarith
  have h : 1 / 768 * (1 / 2) ≤ f 0 := by
    simpa only [f, Nat.cast_zero, zero_add] using mul_le_mul even_coeff w (by norm_num) (norm_nonneg _)
  have t := s.le_tsum 0 fun k _ => f0 k
  have big : 1 / 2 ^ 11 < ripple evenTable 0.016 := by
    rw [ripple]
    change _ < 2 * ∑' k, f k
    norm_num at h ⊢
    linarith
  refine ⟨big, lt_of_le_of_lt ?_ big⟩
  rw [one_div, ← rpow_natCast, ← rpow_neg two_pos.le]
  exact rpow_le_rpow_of_exponent_le one_le_two (by norm_num)

end Glaze.Witness
