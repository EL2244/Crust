import MoulinCores.Proof.Table.Magnitudes
import MoulinCores.Statement.Test

/-! # Exponential moments of the table and of the log-ratio -/
noncomputable section
namespace MoulinCores
open Common Common.Gauss Finset Real Table
open scoped ENNReal

/-- Under a symmetric distribution an exponential has the mean of a hyperbolic cosine. -/
theorem mean_exp_symm (p : PMF ℤ) (h : ∀ x, p (-x) = p x) (l : ℝ) :
    mean p (fun x => .ofReal (exp (l * x))) = 1 + mean p fun x => .ofReal (cosh (l * x) - 1) := by
  have e : mean p (fun x => .ofReal (exp (l * x))) = mean p fun x => .ofReal (exp (-(l * x))) := by
    unfold mean
    rw [← (Equiv.neg ℤ).tsum_eq]
    simp [h]
  refine (ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 ?_
  rw [two_mul]
  nth_rw 2 [e]
  rw [← mean_add, ← mean_const p 1, ← mean_add, ← mean_mul]
  refine mean_congr p fun x _ => ?_
  rw [← ENNReal.ofReal_add (exp_pos _).le (exp_pos _).le, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add zero_le_one (sub_nonneg.2 (one_le_cosh _)), ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two, cosh_eq]
  congr 1; ring

/-- One place is subgaussian with the variance 9. -/
theorem entry_mgf (l : ℝ) : mean entry (fun x => .ofReal (exp (l * x))) ≤ .ofReal (exp (l ^ 2 * 9 / 2)) := by
  have g := mgf_le (s := 3) (by norm_num) l
  rw [show (3 : ℝ) ^ 2 = 9 by norm_num, mean_exp_symm _ (fun x => by simpa using gauss_neg (s := 3) (by norm_num) 0 x)] at g
  rw [mean_exp_symm _ fun x => by rw [entry_apply, entry_apply, mass_neg]]
  refine le_trans (add_le_add le_rfl (ENNReal.tsum_le_tsum fun x => ?_)) g
  by_cases hx : x = 0
  · simp [hx]
  · exact mul_le_mul' (entry_le_gauss hx) le_rfl

theorem stepSize_ge {k : ℕ} (hk : Scale k) : 20460 ≤ stepSize k := by
  rcases hk with rfl | rfl | rfl <;> norm_num [stepSize]
theorem stepSize_pos {k : ℕ} (hk : Scale k) : 0 < stepSize k := lt_of_lt_of_le (by norm_num) (stepSize_ge hk)

/-- The log-ratio, place by place. -/
theorem logRatio_eq {k : ℕ} (hk : Scale k) (ν x : Vec 5 ℤ) :
    logRatio k ν x = ∑ i, (-(ν i / stepSize k / 9) * x i - (ν i / stepSize k) ^ 2 / 18) := by
  have := (stepSize_pos hk).ne'
  unfold logRatio
  push_cast
  rw [mul_sum, ← sum_add_distrib, neg_div, sum_div, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by field_simp; ring

theorem exp_logRatio {k : ℕ} (hk : Scale k) (ν x : Vec 5 ℤ) (s : ℝ) : ENNReal.ofReal (exp (s * logRatio k ν x)) =
    ∏ i, .ofReal (exp (s * (-(ν i / stepSize k / 9) * x i - (ν i / stepSize k) ^ 2 / 18))) := by
  rw [logRatio_eq hk, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]

/-- `B²/2`. -/
def spread (k : ℕ) : ℝ := 843 ^ 2 / (18 * stepSize k ^ 2)

theorem sum_shift_le {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (h : ShortShift ν) : ∑ i, (ν i / stepSize k) ^ 2 / 18 ≤ spread k := by
  have h1 : ∑ i, (ν i : ℝ) ^ 2 ≤ 843 ^ 2 := by exact_mod_cast h.1
  have := stepSize_pos hk
  simp only [div_pow, div_div, ← sum_div, spread, mul_comm (18 : ℝ)]
  gcongr

/-- The exponential moments of the log-ratio lie under those of a normal value with mean `-B²/2` and variance `B²`. -/
theorem table_mgf {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (h : ShortShift ν) {s : ℝ} (hs : 0 ≤ s * (s - 1)) :
    mean table (fun x => .ofReal (exp (s * logRatio k ν x))) ≤ .ofReal (exp (s * (s - 1) * spread k)) := by
  simp only [exp_logRatio hk]
  rw [mean_table_prod fun i x => .ofReal (exp (s * (-(ν i / stepSize k / 9) * x - (ν i / stepSize k) ^ 2 / 18)))]
  calc _ ≤ ∏ i, ENNReal.ofReal (exp (s * (s - 1) * ((ν i / stepSize k) ^ 2 / 18))) := prod_le_prod' fun i _ => ?_
    _ = .ofReal (exp (s * (s - 1) * ∑ i, (ν i / stepSize k) ^ 2 / 18)) := by
      rw [mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (exp_le_exp.2 (mul_le_mul_of_nonneg_left (sum_shift_le hk h) hs))
  set t := ν i / stepSize k
  have e (x : ℤ) : ENNReal.ofReal (exp (s * (-(t / 9) * x - t ^ 2 / 18))) =
      .ofReal (exp (-(s * t ^ 2 / 18))) * .ofReal (exp (-(s * t / 9) * x)) := by
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
  simp only [e, mean_mul]
  refine (mul_le_mul' le_rfl (entry_mgf _)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring

end MoulinCores
