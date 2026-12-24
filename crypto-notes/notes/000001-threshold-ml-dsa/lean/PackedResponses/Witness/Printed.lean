import PackedResponses.Witness.Rows
/-! # The cap on listings and the cost of classes at printed rows

The cap J p^h ≤ 1 at J = 2 on the rows that section 4 of proofs/packed-responses.md prices, and the cost of classes on a grid at
the printed row where it is largest. -/
noncomputable section
namespace PackedResponses.Witness
open Classical Finset Function Real Common
open scoped ENNReal

/-- The pass rate 1 / M of a row of Rime with the printed columns lnMZ / 10^6, L and V / 10^5, with ln M raised by the factor r. -/
def pass (lnMZ L V : ℕ) (r : ℝ) : ℝ≥0∞ := .ofReal (exp (-(r * (lnMZ * 10 ^ 6 / (64 * L ^ 2 * (V * 10 ^ 5))))))

theorem exp_le_half {x : ℝ} (h : 0.6931471808 ≤ x) : ENNReal.ofReal (exp (-x)) ≤ 1 / 2 := by
  have : exp (-x) ≤ 1 / 2 := by
    rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [exp_neg, exp_log two_pos, one_div]]
    exact exp_le_exp.2 (by linarith [log_two_lt_d9])
  refine (ENNReal.ofReal_le_ofReal this).trans_eq ?_
  rw [ENNReal.ofReal_div_of_pos two_pos]; simp
theorem half_lt_exp {x : ℝ} (h : x ≤ 0.6931471803) : 1 / 2 < ENNReal.ofReal (exp (-x)) := by
  have : 1 / 2 < exp (-x) := by
    rw [show (1 / 2 : ℝ) = exp (-log 2) by rw [exp_neg, exp_log two_pos, one_div]]
    exact exp_lt_exp.2 (by linarith [log_two_gt_d9])
  refine lt_of_eq_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).2 this)
  rw [ENNReal.ofReal_div_of_pos two_pos]; simp
theorem cap_of_le {p : ℝ≥0∞} (h : p ≤ 1 / 2) : p ≤ 1 ∧ (2 : ℕ) * p ^ 1 ≤ 1 := by
  refine ⟨h.trans (by simp), ?_⟩
  rw [pow_one]
  refine (mul_le_mul_right h _).trans_eq ?_
  rw [one_div]; exact_mod_cast ENNReal.mul_inv_cancel (a := 2) (by simp) (by simp)
theorem index_of_lt {p : ℝ≥0∞} (h : 1 / 2 < p) : 1 < (2 : ℕ) * p ^ 1 ∧ index 2 (p ^ 1) 1 < p ^ 1 := by
  rw [pow_one]
  have c : (1 : ℝ≥0∞) < (2 : ℕ) * p := by
    rw [mul_comm, ← ENNReal.div_lt_iff (by simp) (by simp)]; exact_mod_cast h
  refine ⟨c, lt_of_eq_of_lt ?_ h⟩
  simp only [← mean_ind_eq, index, mean_bind, mean_biased, min_eq_right c.le]
  simp [mean_unif, ind]

/-- **The cap is met at printed rows,** at J = 2. In turns one worker is honest: the Fano plane and Rime's 5 of 5 as printed, and
four blocks and Rime's 4 of 4 with ln M raised by a tenth. On the ramp the certified pass rates 0.779380 and 0.791126 go with four
and five honest workers. -/
theorem capMet : (∀ p ∈ [pass 270500 6 1618 1, pass 4839 1 1072 1, pass 25420 2 1567 1.1, pass 5206 1 1280 1.1],
      p ≤ 1 ∧ (2 : ℕ) * p ^ 1 ≤ 1) ∧
    ∀ x ∈ [(4, 0.779380), ((5, 0.791126) : ℕ × ℝ)], ENNReal.ofReal x.2 ≤ 1 ∧ (2 : ℕ) * ENNReal.ofReal x.2 ^ x.1 ≤ 1 := by
  constructor
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact cap_of_le (exp_le_half (by norm_num))
  · have g (h : ℕ) (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (c : 2 * x ^ h ≤ 1) :
        ENNReal.ofReal x ≤ 1 ∧ (2 : ℕ) * ENNReal.ofReal x ^ h ≤ 1 := by
      refine ⟨ENNReal.ofReal_le_one.2 x1, ?_⟩
      rw [← ENNReal.ofReal_pow x0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_one.2 (by exact_mod_cast c)
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    constructor <;> exact g _ _ (by norm_num) (by norm_num) (by norm_num)
/-- **Control: the cap fails at printed rows.** On four blocks and at Rime's 4 of 4, with ln M as printed or raised by 1% or by 9%,
two listings pass the cap, and the index gives a list less than the chance p. -/
theorem capMissed : ∀ r ∈ [1, 1.01, (1.09 : ℝ)], ∀ p ∈ [pass 25420 2 1567 r, pass 5206 1 1280 r],
    1 < (2 : ℕ) * p ^ 1 ∧ index 2 (p ^ 1) 1 < p ^ 1 := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> exact index_of_lt (half_lt_exp (by norm_num))

theorem delta_long : Gauss.delta 0.6127 ≤ 0.00122 := by
  have h := Gauss.delta_le_geom (s := 0.6127) (by norm_num)
  have e : (1641 : ℝ) ≤ exp 7.41 := by
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 20)
    norm_num [sum_range_succ, Nat.factorial]
  have b : exp (-2 * π ^ 2 * 0.6127 ^ 2) ≤ 1 / 1641 := by
    refine le_trans (exp_le_exp.2 (show _ ≤ -7.41 by nlinarith [pi_gt_d6])) ?_
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) e
  have b0 := exp_pos (-2 * π ^ 2 * 0.6127 ^ 2)
  rw [← div_eq_mul_inv] at h
  refine h.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)]
  linarith
/-- **The grid at Rime's 5 of 5,** with five workers, V = 107,200,000 and K = 244. For L = 31 and some matrix, the packed draw on
the grid meets the premise of Joined at 0.15 / e_s, and the classes of 2^64 sessions cost under 0.022 at this rate. At the rate
0.06 / e_s they would cost over 0.05, so the figure 0.02 of GridFigures does not reach this row. -/
theorem gridLongRow : (∃ A, Draw.Fits ⟨diag √(32 * 107200000) √107200000, 0,
      fun y => keep 16896 √107200000 (1.00122 / 16896) A 0 0 y.1⟩ 33091 (0.15 / es)) ∧
    5 * 244 * 2 ^ 64 * cost (0.15 / es) < 0.022 ∧ 0.05 < 5 * 244 * 2 ^ 64 * cost (0.06 / es) := by
  have e1 : 1 ≤ es := by unfold es; norm_num
  have e2 : es ≤ 1.0001 := by unfold es; norm_num
  obtain ⟨l, u⟩ := Proof.le_825
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, hA⟩ : ∃ A, Smoothing.Even (1 / 2 ^ 240) 11000 950 A := by
      by_contra c
      have := Smoothing.figures.1 (11000, 950) (by simp)
      rw [Smoothing.Mostly, mean_congr _ (g' := fun _ => 1) fun A _ => ind_pos fun h => c ⟨A, h⟩, mean_const] at this
      exact absurd this (by simpa using one_lt_pow₀ ENNReal.one_lt_two (by norm_num))
    have s₁ : 45335 ≤ √(32 * 107200000) := le_sqrt_of_sq_le (by norm_num)
    have s₂ : 1183 ≤ √107200000 := le_sqrt_of_sq_le (by norm_num)
    have := (gridFits √(32 * 107200000) _ (by linarith) s₂).2 33091 31 16896 (1.00122 / 16896) A (le_trans (by norm_num) s₁) rfl
      (by norm_num)
      (fun a => (normaliserBound (by norm_num) (by norm_num) (show ((0.6127 : ℝ) * (16896 : ℕ)) ^ 2 ≤ _ by norm_num) (by norm_num) 0 a).trans
        (ENNReal.ofReal_le_ofReal (by push_cast; gcongr; linarith [delta_long])))
      fun w u a b t => (hA w u (fun i => by linarith [a i]) (fun i => by linarith [b i]) t).trans (by norm_num)
    refine ⟨A, this.1, this.2.1, le_trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by linarith))) this.2.2⟩
    refine le_trans ?_ (pow_le_pow_left₀ (a := 99878 / 100000) (by norm_num) (by norm_num [q]) _)
    rw [div_pow, show (0.15 : ℝ) = 15 / 100 by norm_num, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : 15 * 100000 ^ 1536 ≤ 99878 ^ 1536 * 100)
  · have c : cost (0.15 / es) ≤ 1.4145 / 2 ^ 83 / 0.15 := by
      rw [cost, div_div_eq_mul_div]; gcongr; nlinarith
    linarith
  · have c : 1.4142 / 2 ^ 83 / 0.06 ≤ cost (0.06 / es) := by
      rw [cost, div_div_eq_mul_div]; gcongr; nlinarith
    linarith
end PackedResponses.Witness
