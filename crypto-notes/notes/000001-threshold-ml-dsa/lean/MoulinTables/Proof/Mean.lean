import MoulinTables.Proof.Mean.Turn
import MoulinTables.Statement.Test
import Moulin.Proof.Rates
import Common.Tools.Given
import Common.Tools.Challenge

/-! # The excess in the mean over an admitted challenge -/
noncomputable section
namespace MoulinTables
open Common Finset Classical Mean
open MoulinCores (Chal bits)
open scoped ENNReal
attribute [local irreducible] Ball good
namespace Mean

theorem bits_le {x : ℝ} {n : ℕ} (h : n ≤ x) : bits x ≤ 1 / 2 ^ n := by
  rw [bits, one_div, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)
theorem bits_pos (x : ℝ) : 0 < bits x := Real.rpow_pos_of_pos two_pos _
theorem wide_le : bits 82.7 ≤ 1.2312 / 2 ^ 83 := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_
  rw [bits, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, show (-82.7 * (10 : ℕ) : ℝ) = -(827 : ℕ) by norm_num, Real.rpow_neg two_pos.le,
    Real.rpow_natCast, div_pow, ← pow_mul, show 83 * 10 = 827 + 3 from rfl, pow_add, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem le_goal : 1.5157 / 2 ^ 62 ≤ bits 61.4 := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (bits_pos _).le ?_
  rw [bits, ← Real.rpow_natCast (2 ^ _), ← Real.rpow_mul two_pos.le, show (-61.4 * (5 : ℕ) : ℝ) = -(307 : ℕ) by norm_num, Real.rpow_neg two_pos.le,
    Real.rpow_natCast, div_pow, ← pow_mul, show 62 * 5 = 307 + 3 from rfl, pow_add, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
theorem squares_nonneg {n : ℕ} (v : Fin n → ℤ) : (0 : ℝ) ≤ (∑ i, v i ^ 2 : ℤ) := by exact_mod_cast sum_nonneg fun i _ => sq_nonneg (v i)
theorem squares_le {n b : ℕ} {v : Fin n → ℤ} (h : size v ≤ b) : ((∑ i, v i ^ 2 : ℤ) : ℝ) ≤ n * b ^ 2 := by
  have : ∑ i, v i ^ 2 ≤ n * (b : ℤ) ^ 2 := (sum_le_card_nsmul _ _ _ fun i _ => sq_le_sq.2 ((size_le_iff_abs.1 h i).trans (le_abs_self _))).trans (by simp)
  exact_mod_cast this
theorem excess_nonneg (ν : Pair) : 0 ≤ excess ν := by
  exact add_nonneg (add_nonneg (mul_nonneg (bits_pos _).le (squares_nonneg _)) (mul_nonneg (bits_pos _).le (squares_nonneg _))) (bits_pos _).le
theorem excess_le_one {ν : Pair} (h1 : size ν.1 ≤ 49 * 4) (h2 : size ν.2 ≤ 49 * 4) : excess ν ≤ 1 := by
  have a := mul_le_mul (bits_le (x := 82.7) (n := 80) (by norm_num)) (squares_le h1) (squares_nonneg _) (by positivity)
  have b := mul_le_mul (bits_le (x := 81) (n := 80) (by norm_num)) (squares_le h2) (squares_nonneg _) (by positivity)
  have c := bits_le (x := 80) (n := 80) (by norm_num)
  unfold excess
  refine (add_le_add (add_le_add a b) c).trans (by norm_num)
/-- The sum of the excess over the admitted challenges of weight 49. -/
theorem sum_excess {s : Pair} (h1 : size s.1 ≤ 4) (hk : KeyTest s) : ∑ c ∈ good, excess (shift c s) ≤ #good * (1.51 / 2 ^ 62) := by
  have g : ((∑ i, s.1 i ^ 2 : ℤ) : ℝ) + 12 * (∑ i, s.2 i ^ 2 : ℤ) ≤ 138100 := by
    have := hk.1
    rw [gram, Pi.add_apply, Pi.mul_apply, cross_zero, cross_zero] at this
    exact_mod_cast this
  have a := squares_le h1; have a0 := squares_nonneg s.1; have b0 := squares_nonneg s.2
  simp only [excess, shift, sum_add_distrib, ← mul_sum, ← Int.cast_sum, sum_length, sum_const, nsmul_eq_mul]
  generalize ((∑ i, s.1 i ^ 2 : ℤ)) = x at *
  generalize ((∑ i, s.2 i ^ 2 : ℤ)) = y at *
  have u := mul_le_mul_of_nonneg_right wide_le a0
  have v := mul_le_mul_of_nonneg_right (bits_le (x := 81) (n := 81) (by norm_num)) b0
  have w := bits_le (x := 80) (n := 80) (by norm_num)
  have one : bits 82.7 * (49 * x) + bits 81 * (49 * y) + bits 80 ≤ 1.51 / 2 ^ 62 := by
    push_cast at a
    norm_num at *
    linarith
  have := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α := ℝ) #good)
  push_cast
  linarith
/-- Means under the uniform distribution on the ball, of functions that vanish off the filter. -/
theorem mean_good (f : Chal → ℝ≥0∞) : mean (PMF.uniformOfFinset Ball Ball_nonempty) (fun c => if Admitted c then f c else 0) =
    (#Ball : ℝ≥0∞)⁻¹ * ∑ c ∈ good, f c := by
  rw [mean, tsum_eq_sum (s := Ball) fun c hc => by simp [hc], sum_congr rfl fun c hc => by rw [PMF.uniformOfFinset_apply_of_mem _ hc], ← mul_sum,
    ← sum_filter]
  exact congrArg _ (sum_congr (ext fun c => mem_filter.trans mem_good.symm) fun _ _ => rfl)
/-- At least one answer of the hash in 18 gives an admitted challenge. -/
theorem admitted_share : 1 ≤ 18 * ballLaw.toOuterMeasure {c | Admitted c} := by
  rw [← mean_ind, ballLaw, mean_map']
  exact Moulin.Rates.filter_chance.trans (mul_le_mul (by simp) (mean_mono _ fun o _ => ind_mono And.right) zero_le zero_le)
end Mean

theorem meanExcess : MeanExcess := fun s h1 h2 hk => by
  set π := ballLaw.toOuterMeasure {c | Admitted c}
  set δ : ℝ≥0∞ := 1 / 2 ^ 400
  set M := ENNReal.ofReal (1.51 / 2 ^ 62)
  have share : 1 ≤ 18 * π := admitted_share
  have count : (#Ball : ℝ≥0∞)⁻¹ * #good ≤ π + δ := by
    have := (event_le_add_excess _ ballLaw {c | Admitted c}).trans (add_le_add le_rfl excess_ballLaw)
    rwa [← mean_ind, show (fun c => ind (Admitted c)) = fun c => if Admitted c then 1 else 0 from rfl, mean_good, sum_const, nsmul_eq_mul,
      mul_one] at this
  have up : π * mean (given ballLaw Admitted) (fun c => .ofReal (excess (shift c s))) ≤ (π + δ) * M + δ := by
    rw [mul_mean_given]
    calc _ ≤ mean ballLaw fun c => if Admitted c then min (.ofReal (excess (shift c s))) 1 else 0 := by
          refine mean_mono _ fun c hc => ?_
          obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hc
          have le : excess (shift (sampleInBall o) s) ≤ 1 := excess_le_one (ν := (scale (sampleInBall o) s.1, scale (sampleInBall o) s.2))
            (size_scale_challenge_int o h1) (size_scale_challenge_int o h2)
          rw [min_eq_left (ENNReal.ofReal_le_one.2 le)]
      _ ≤ _ := by
          refine (mean_le_add_excess _ (PMF.uniformOfFinset Ball Ball_nonempty) fun c => by split_ifs <;> simp).trans
            (add_le_add ?_ ((excess_comm _ _).trans_le excess_ballLaw))
          rw [mean_good]
          refine (mul_le_mul_right ((sum_le_sum fun c _ => min_le_left _ _).trans (?_ : _ ≤ #good * M)) _).trans
            ((mul_assoc ..).symm.trans_le (mul_le_mul_left count _))
          rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => excess_nonneg _, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (sum_excess h1 hk)
  have M1 : M ≤ 1 := ENNReal.ofReal_le_one.2 (by norm_num)
  have last : (π + δ) * M + δ ≤ π * (M + 36 * δ) := by
    calc _ ≤ π * M + δ * 1 + δ := by rw [add_mul]; gcongr
      _ = π * M + 1 * (2 * δ) := by ring
      _ ≤ π * M + 18 * π * (2 * δ) := by gcongr
      _ = _ := by ring
  have ne : π ≠ 0 := fun e => by simp [e] at share
  refine ((ENNReal.mul_le_mul_iff_right ne (event_ne_top _ _)).1 (up.trans last)).trans ?_
  have d : 36 * δ ≤ .ofReal (0.0057 / 2 ^ 62) := by
    have : δ ≤ .ofReal (1 / 2 ^ 100) := by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
      exact ENNReal.div_le_div_left (pow_le_pow_right' one_le_two (by norm_num)) _
    refine (mul_le_mul_right this _).trans ?_
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  refine (add_le_add le_rfl d).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_trans (by norm_num) le_goal)

end MoulinTables
