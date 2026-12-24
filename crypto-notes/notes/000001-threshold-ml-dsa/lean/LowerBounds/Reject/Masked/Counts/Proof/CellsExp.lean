import LowerBounds.Reject.Masked.Counts.Proof.Numbers
/-! # Rational bounds on exponentials and on the normal tail at two cuts -/
noncomputable section
namespace LowerBounds.Reject.Masked.Counts.Cells
open MeasureTheory ProbabilityTheory Real Finset

theorem exp_le_of (k : ℕ) {x E : ℝ} (h0 : k ≤ x) (h1 : x ≤ k + 1)
    (h : 2.7182818286 ^ k * (1 + (x - k) + (x - k) ^ 2 / 2 + (x - k) ^ 3 / 6 + (x - k) ^ 4 / 24 + (x - k) ^ 5 / 100) ≤ E) :
    exp x ≤ E := by
  have e : exp x = exp 1 ^ k * exp (x - k) := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  have h2 := exp_bound' (x := x - k) (by linarith) (by linarith) (n := 5) (by norm_num)
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h2
  rw [e]
  refine le_trans (mul_le_mul (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le k) (h2.trans_eq ?_) (exp_pos _).le
    (by positivity)) h
  push_cast; ring

theorem le_exp_of (k : ℕ) {x E : ℝ} (h0 : k ≤ x)
    (h : E ≤ 2.7182818283 ^ k * (1 + (x - k) + (x - k) ^ 2 / 2 + (x - k) ^ 3 / 6 + (x - k) ^ 4 / 24 + (x - k) ^ 5 / 120)) :
    E ≤ exp x := by
  have e : exp x = exp 1 ^ k * exp (x - k) := by rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  have hr : 0 ≤ x - k := by linarith
  have h2 := sum_le_exp_of_nonneg hr 6
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h2
  rw [e]
  refine h.trans (mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le k) (le_trans (le_of_eq ?_) h2)
    (by positivity) (by positivity))
  push_cast; ring

theorem exp_neg_le {u d : ℝ} (hu : 0 ≤ u) (h : 1 ≤ d * (1 + u + u ^ 2 / 2 + u ^ 3 / 6)) : exp (-u) ≤ d := by
  have h2 := sum_le_exp_of_nonneg hu 4
  simp only [sum_range_succ, range_zero, sum_empty, Nat.factorial] at h2
  have h3 : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ exp u := le_trans (le_of_eq (by push_cast; ring)) h2
  have hp : 0 < 1 + u + u ^ 2 / 2 + u ^ 3 / 6 := by positivity
  have hd : 0 ≤ d := by nlinarith
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos u)]
  exact h.trans (mul_le_mul_of_nonneg_left h3 hd)

theorem root_two_pi : 2.50662 ≤ √(2 * π) ∧ √(2 * π) ≤ 2.50663 :=
  ⟨le_sqrt_of_sq_le (by nlinarith [pi_gt_d6]), sqrt_le_iff.2 ⟨by norm_num, by nlinarith [pi_lt_d6]⟩⟩

theorem pdf_eq (t : ℝ) : gaussianPDFReal 0 1 t = 1 / (√(2 * π) * exp (t ^ 2 / 2)) := by
  rw [show gaussianPDFReal 0 1 t = Gauss.phi t from rfl, Gauss.phi_eq, neg_div, exp_neg]; field_simp

theorem pdf_le {t E : ℝ} (hE : 0 < E) (h : E ≤ exp (t ^ 2 / 2)) : gaussianPDFReal 0 1 t ≤ 1 / (2.50662 * E) := by
  rw [pdf_eq]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul root_two_pi.1 h hE.le (sqrt_nonneg _))

theorem inv_tail_le {K E Bq : ℝ} (hK : 2 ≤ K) (h : exp (K ^ 2 / 2) ≤ E)
    (hB : 2.50663 * E ≤ Bq * (1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7))
    (hg : 0 < 1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7) : 1 / tail K ≤ Bq := by
  have h1 := tail_ge hK
  rw [pdf_eq] at h1
  generalize 1 / K - 1 / K ^ 3 + 3 / K ^ 5 - 15 / K ^ 7 = g at *
  have h2 : √(2 * π) * exp (K ^ 2 / 2) ≤ Bq * g :=
    (mul_le_mul root_two_pi.2 h (exp_pos _).le (by norm_num)).trans hB
  have hp : 0 < √(2 * π) * exp (K ^ 2 / 2) := by positivity
  refine (one_div_le_one_div_of_le (by positivity) h1).trans ?_
  rw [one_div_mul_eq_div, one_div_div, div_le_iff₀ hg]
  exact h2

theorem inv_tail_a : 1 / tail 7.6 ≤ 67543000000000 :=
  inv_tail_le (E := 3487000000000) (by norm_num) (exp_le_of 28 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)

theorem inv_tail_b : 1 / tail 8 ≤ 1607500000000000 :=
  inv_tail_le (E := 78963000000000) (by norm_num) (exp_le_of 32 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)

theorem depth_a {κ : ℝ} (h0 : 0 < κ) (h4 : κ ≤ 4) : 7.7196 ≤ depth 7.6 κ :=
  depth_ge (by norm_num) h0 h4 (by norm_num) (by norm_num)

theorem depth_b {κ : ℝ} (h0 : 0 < κ) (h4 : κ ≤ 4) : 8.1147 ≤ depth 8 κ :=
  depth_ge (by norm_num) h0 h4 (by norm_num) (by norm_num)

/-- The mean of the two weights at the cut 7.6. -/
theorem both_a {ϱ ϱ' t E Bo : ℝ} (h0 : 0 ≤ ϱ) (h1 : ϱ ≤ ϱ') (h2 : ϱ' < 1) (ht : 0 < t)
    (htK : t ^ 2 * (1 + ϱ') ≤ 7.6 ^ 2 * (1 - ϱ')) (hE : 0 < E) (h : E ≤ exp (t ^ 2 / 2))
    (hB : 7.7275 * (1 / (2.50662 * E)) * ((1 + ϱ') / (7.6 * t)) * 67543000000000 ≤ Bo) : both 7.6 ϱ ≤ Bo := by
  have hp := tail_pos 7.6
  have h3 : gaussianPDFReal 0 1 7.6 / tail 7.6 ≤ 7.7275 := by
    have := tail_ge (K := 7.6) (by norm_num)
    have h4 := gaussianPDFReal_nonneg 0 1 7.6
    rw [div_le_iff₀ hp]
    norm_num at this ⊢
    linarith
  refine (both_le (by norm_num) h0 h1 h2 ht htK).trans (le_trans (le_of_eq ?_) (le_trans
    (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul h3 (pdf_le hE h) (gaussianPDFReal_nonneg _ _ _) (by norm_num))
      (show 0 ≤ (1 + ϱ') / (7.6 * t) by have : 0 ≤ ϱ' := h0.trans h1; positivity)) inv_tail_a (by positivity)
      (by have : 0 ≤ ϱ' := h0.trans h1; positivity)) hB))
  field_simp

end LowerBounds.Reject.Masked.Counts.Cells
