import LowerBounds.Reject.Checked.Proof.Bound
import LowerBounds.Reject.Gauss.Proof.Numbers
/-! # The counts at an error of `2^-64` -/
noncomputable section
namespace LowerBounds.Reject.Checked
open Real LowerBounds.Reject.Gauss
open scoped ENNReal

theorem attempts65 {T : ℕ} {D : Type} {M : Model T 11 256 D} (h : Mldsa65 M) (hk : M.KeyFreeChecked (1 / 2 ^ 64))
    (m : ℕ) {r s t κ N : ℝ} (hm : 2 ≤ m) (hmT : m ≤ T) (hr : r ^ m ≤ 1 + m / (8 ^ 2 + m))
    (hs : s ^ 2 ≤ 1 - 2 * (m * 49) * (17 / 168) / (256 * T)) (hT : T ≤ t ^ 2) (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (ht1 : t * 0.009338 < 1) (hκ0 : 0 ≤ κ) (hκm : κ ≤ 2 * m) (hκ : κ ≤ 8 * r * s * T * 0.020277) (hN : 0 < N)
    (hc : N ≤ (∑ i ∈ Finset.range 8, (κ / 16) ^ i / i.factorial) ^ 16 * (1 - t * 0.009338) ^ 2) :
    M.passHonest ≤ ENNReal.ofReal (1 / N) := by
  have hm0 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hmT' : (m : ℝ) ≤ T := by exact_mod_cast hmT
  have hT0 : (0 : ℝ) < T := by linarith
  have hw1 : ∀ q, weight65 q ≤ 17 / 168 := fun q => by unfold weight65; split_ifs <;> norm_num
  have hw : Weights ((256 : ℕ) * T) (m * 49) weight65 := ⟨weights65.1, weights65.2.1, fun q => by
    have := mul_le_mul_of_nonneg_left (hw1 q) (show (0 : ℝ) ≤ 2 * (m * 49) by positivity)
    push_cast; linarith⟩
  have hx : gain (T * (1 / 2 ^ 64)) 8 ≤ t * 0.009338 := by
    have e : gain (T * (1 / 2 ^ 64)) 8 = √T * gain (1 / 2 ^ 64) 8 := by
      rw [gain, gain, sqrt_mul hT0.le, mul_assoc]
    rw [e]
    exact mul_le_mul (sqrt_le_iff.2 ⟨ht0, hT⟩) gain_eight (gain_nonneg _ _) ht0
  have hd : s ≤ √(discount ((256 : ℕ) * T) (m * 49) weight65) := by
    refine le_sqrt_of_sq_le ?_
    rcases (sq_nonneg s).eq_or_lt with h0 | h0
    · rw [← h0]
      exact Finset.prod_nonneg fun q _ => rpow_nonneg (by
        rw [sub_nonneg, div_le_one (by positivity)]; exact (hw.2.2 q).le) _
    calc s ^ 2 = ∏ q, (s ^ 2) ^ weight65 q := by rw [← rpow_sum_of_pos h0, weights65.2.1, rpow_one]
      _ ≤ _ := Finset.prod_le_prod₀ (fun q _ => by positivity) fun q _ => rpow_le_rpow h0.le (hs.trans (by
          have := hw1 q
          push_cast; gcongr)) (weights65.1 q)
  have hL : 8 * r ≤ depth m 8 := by
    unfold depth
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← pow_rpow_inv_natCast hr0 (show m ≠ 0 by omega), one_div]
    exact rpow_le_rpow (by positivity) hr (by positivity)
  have hL0 := depth_pos m (K := 8) (by norm_num)
  have main := lowerBound_holds T 11 256 D M 49 (1 / 2 ^ 64) 0.020277 8 κ weight65 m h.1 h.2.1 (by norm_num)
    (challengesOk65 h) hm hw (wide65 h) (by norm_num) hk (by norm_num) (hx.trans_lt ht1) hκ0 hκm
    (hκ.trans (by gcongr))
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 < 1 - gain (T * (1 / 2 ^ 64)) 8 := by linarith
  rw [exp_neg, ← one_div, div_div]
  refine one_div_le_one_div_of_le hN (hc.trans ?_)
  rw [show exp κ = exp (κ / 16) ^ 16 by rw [← exp_nat_mul]; congr 1; push_cast; ring]
  have h2 : 0 ≤ 1 - t * 0.009338 := by linarith
  gcongr
  exact Real.sum_le_exp_of_nonneg (by positivity) 8

theorem attemptsMldsa65_holds : AttemptsMldsa65 := by
  have e : ∀ N : ℕ, 0 < N → ENNReal.ofReal (1 / (N : ℝ)) = 1 / (N : ℝ≥0∞) := fun N hN => by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  refine fun D => ⟨fun M h hk => ?_, fun M h hk => ?_, fun M h hk => ?_, fun M h hk => ?_⟩
  · refine (attempts65 h hk 2 (r := 1.01503) (s := 0.9956) (t := 3) (κ := 1.475) (N := (4 : ℕ)) le_rfl (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) ?_).trans (e 4 (by norm_num)).le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  · refine (attempts65 h hk 2 (r := 1.01503) (s := 0.997) (t := 3.6056) (κ := 2.134) (N := 15 / 2) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_).trans (le_of_eq ?_)
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
    · rw [one_div_div, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  · refine (attempts65 h hk 2 (r := 1.01503) (s := 0.9977) (t := 4.1232) (κ := 2.7926) (N := (15 : ℕ)) le_rfl
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_).trans (e 15 (by norm_num)).le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  · refine (attempts65 h hk 6 (r := 1.01379) (s := 0.9982) (t := 8.1854) (κ := 10.998) (N := (50000 : ℕ))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_).trans (e 50000 (by norm_num)).le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

end LowerBounds.Reject.Checked
