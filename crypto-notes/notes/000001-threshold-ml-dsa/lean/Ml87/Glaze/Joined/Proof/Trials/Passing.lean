import Ml87.Glaze.Joined.Proof.Trials.Table
-- A copy of `Glaze.Joined.Proof.Trials.Passing` at the constants of ML-DSA-87.
/-! # The mask: its chance to meet both bounds, and its spread -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Common.Gauss Classical Real
open Finset hiding image
open scoped ENNReal

theorem mask_ne : (7873920 : ℝ) ≠ 0 := by norm_num
/-- The chance that `D_σ` misses a bound. -/
theorem miss_le : mean testMask (fun z => ind ¬ Within z) ≤ .ofReal 0.52 := by
  have a := norm_tail (m := 70) (s := 7873920) (k := 1.1) (by norm_num) (by norm_num)
  have b := tail_both (s := 7873920) (T := 4 * 7873920) (by norm_num) (by norm_num)
  have a' : ((1.1 : ℝ) * exp ((1 - 1.1 ^ 2) / 2)) ^ 70 ≤ 0.51 := by
    have : exp ((1 - 1.1 ^ 2) / 2 : ℝ) ≤ 0.900326 := by
      rw [show ((1 - 1.1 ^ 2) / 2 : ℝ) = -0.105 by norm_num, exp_neg]
      refine inv_le_of_inv_le₀ (by norm_num) (le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 5))
      norm_num [sum_range_succ, Nat.factorial]
    exact (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left this (by norm_num)) _).trans (by norm_num)
  have b' : 2 * (exp (-((4 * 7873920 : ℕ) : ℝ) ^ 2 / (2 * 7873920 ^ 2)) / (7873920 * √(2 * π)) * (1 + 7873920 ^ 2 / ((4 * 7873920 : ℕ) : ℝ))) ≤ 0.0001 := by
    have : exp (-((4 * 7873920 : ℕ) : ℝ) ^ 2 / (2 * 7873920 ^ 2)) ≤ 1 / 2.7 ^ 8 := by
      rw [show -((4 * 7873920 : ℕ) : ℝ) ^ 2 / (2 * 7873920 ^ 2) = -((8 : ℕ) * 1) by norm_num, exp_neg, exp_nat_mul, one_div]
      gcongr; linarith [exp_one_gt_d9]
    calc _ ≤ 2 * (1 / 2.7 ^ 8 / (7873920 * 2.5) * (1 + 7873920 ^ 2 / ((4 * 7873920 : ℕ) : ℝ))) := by gcongr; exact sqrt_ge
      _ ≤ _ := by norm_num
  calc _ ≤ mean testMask fun z => ind (((1.1 : ℝ) ^ 2 * 7873920 ^ 2 * (70 : ℕ) ≤ ∑ i, (z i : ℝ) ^ 2) ∨ ∃ j ∈ (univ : Finset (Fin 70)), ((4 * 7873920 : ℕ) : ℤ) ≤ |z j|) :=
        mean_ind_mono _ fun z _ hz => by
          rcases not_and_or.1 hz with h | h
          · have : ((5251282789294080 : ℤ) : ℝ) ≤ ((∑ j, z j ^ 2 : ℤ) : ℝ) := Int.cast_le.2 (not_le.1 h).le
            push_cast at this
            exact .inl (le_trans (by norm_num) this)
          · obtain ⟨j, hj⟩ := not_forall.1 h
            exact .inr ⟨j, mem_univ j, by push_cast; omega⟩
    _ ≤ .ofReal 0.51 + ∑ j : Fin 70, .ofReal 0.0001 := (mean_ind_or_le _ _ _).trans (add_le_add (a.trans (ENNReal.ofReal_le_ofReal a'))
        ((mean_ind_exists_le _ _ _).trans (sum_le_sum fun j _ => (mean_each_coord _ j fun x : ℤ => ind (((4 * 7873920 : ℕ) : ℤ) ≤ |x|)).trans_le
          (b.trans (ENNReal.ofReal_le_ofReal b')))))
    _ ≤ _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem passing_eq : .ofReal passing = mean testMask fun z => ind (Within z) := by
  rw [passing, ← mean_ind, ENNReal.ofReal_toReal (mean_ind_ne_top _ _)]
theorem passing_le : passing ≤ 1 := by
  rw [← ENNReal.ofReal_le_one, passing_eq]; exact mean_ind_le_one _ _
theorem passing_ge : 0.48 ≤ passing := by
  have := toReal_le_add_ofReal (mean_ind_ne_top _ _) (by norm_num) ((mean_ind_add_not testMask Within).ge.trans (add_le_add_right miss_le _))
  rw [mean_ind, ← passing, ENNReal.toReal_one] at this; linarith
theorem trialFigures : TrialFigures := by
  have a := passing_ge
  have b := passing_le
  refine ⟨a, b, fun Qt => exp_le_exp.2 ?_⟩
  have c : (2 : ℝ) ^ (82.8 : ℝ) ≤ 2 ^ 85 / 4.5 := by
    rw [show (82.8 : ℝ) = (414 : ℕ) * ((5 : ℕ) : ℝ)⁻¹ by norm_num, rpow_mul (by norm_num), rpow_natCast, rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num), rpow_natCast, show 414 = 207 + 207 from rfl, pow_add]
    norm_num
  have d : 2.8896 ≤ passing * (6.5 - passing) := by nlinarith
  calc _ ≤ 2 * Qt * 6.5 * 2⁻¹ ^ 85 / (2.8896 : ℝ) := by gcongr
    _ ≤ Qt / (2 ^ 85 / 4.5) := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; have : (0 : ℝ) ≤ Qt := Nat.cast_nonneg _
      norm_num; linarith
    _ ≤ _ := by gcongr

/-- A class modulo `P` has a small mass. -/
theorem class_le (u : Score) : mean (gauss 7873920) (fun y => ind ((y : Score) = u)) ≤ 2⁻¹ ^ 16 := by
  have P : (prime : ℤ) ≠ 0 := by norm_num
  have inj : Function.Injective fun k : ℤ => (u.val : ℤ) + prime * k := fun a b h => by simpa [P] using h
  rw [mean, ← inj.tsum_eq (f := fun x => gauss 7873920 0 x * ind ((x : Score) = u)) fun x hx => by
    have : (x : Score) = ((u.val : ℤ) : Score) := by by_contra c; exact hx (by simp [ind_neg (by simpa using c)])
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 this.symm
    exact ⟨k, by simp only; omega⟩]
  refine (ENNReal.tsum_le_tsum fun k => mul_le_of_le_one_right' (ind_le_one _)).trans ((tsum_gauss_class mask_ne 0 P _).trans_le ?_)
  have s0 : (0 : ℝ) < 7873920 / (prime : ℤ) := by norm_num
  have s1 : (7873920 : ℝ) / (prime : ℤ) ≤ 1 := by norm_num
  have t : theta (7873920 / (prime : ℤ)) 0 ≤ theta 1 0 := (summable_rho s0 0).tsum_le_tsum (fun j => exp_le_exp.2 (by
    rw [neg_div, neg_div]; gcongr)) (summable_rho one_pos 0)
  have t1 := (theta_mem one_pos le_rfl 0).2
  have t2 := le_theta_zero (s := 7873920) (by norm_num)
  have t3 := delta_lt_one le_rfl
  have t4 := sqrt_ge
  rw [show (2⁻¹ ^ 16 : ℝ≥0∞) = .ofReal (2⁻¹ ^ 16) by rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (theta_pos (by norm_num) 0)).2 (((theta_le_zero s0 _).trans t).trans ?_))
  nlinarith
theorem mask_spread (u : Fin 70 → Score) : mean testMask (fun y => ind (∀ j, (y j : Score) = u j)) ≤ 2⁻¹ ^ 1100 := by
  calc _ = mean testMask fun y => ∏ j, ind ((y j : Score) = u j) := mean_congr _ fun y _ => by
        by_cases c : ∀ j, (y j : Score) = u j
        · simp only [ind_pos c, ind_pos (c _), prod_const_one]
        · obtain ⟨j, hj⟩ := not_forall.1 c
          rw [ind_neg c, prod_eq_zero (mem_univ j) (ind_neg hj)]
    _ ≤ ∏ j : Fin 70, 2⁻¹ ^ 16 := (mean_each_prod _ fun j (x : ℤ) => ind ((x : Score) = u j)).trans_le (prod_le_prod' fun j _ => class_le _)
    _ ≤ _ := by
      rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
      exact pow_le_pow_right_of_le_one' (by simp) (by norm_num)

end Glaze.Game.Joined.Trials
