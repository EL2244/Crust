import LowerBounds.Reject.Gauss.Proof.Bound
import LowerBounds.Reject.Gauss.Proof.Challenge
/-! # The constants at an error of `2^-64` -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open Real
open scoped ENNReal

theorem exp_nat_le (k : ℕ) : exp k ≤ 2.7182818286 ^ k := by
  rw [← mul_one (k : ℝ), exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le k

theorem gain_le {K E S : ℝ} (hK : 0 < K) (hE : exp (K ^ 2 / 2) ≤ E) (hS : 0 ≤ S)
    (h : (K + 1 / K) * 2.50663 * E ≤ S ^ 2) : gain (1 / 2 ^ 64) K ≤ 1 / 2 ^ 32 * (1 + S) := by
  have h1 : √(2 * π) ≤ 2.50663 := sqrt_le_iff.2 ⟨by norm_num, by have := pi_lt_d6; norm_num at this ⊢; linarith⟩
  have h2 : rarity K ≤ S ^ 2 := by
    refine le_trans ?_ h
    unfold rarity; gcongr
  have h3 : √(1 / 2 ^ 64 : ℝ) = 1 / 2 ^ 32 := by
    rw [show (1 / 2 ^ 64 : ℝ) = (1 / 2 ^ 32) ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [gain, h3]
  have := sqrt_le_iff.2 ⟨hS, h2⟩
  gcongr

theorem gain_nonneg (ε K : ℝ) : 0 ≤ gain ε K := by unfold gain; positivity

theorem gain_eight : gain (1 / 2 ^ 64) 8 ≤ 0.009338 := by
  refine (gain_le (E := 2.7182818286 ^ 32) (S := 40103000) (by norm_num) ?_ (by norm_num) (by norm_num)).trans
    (by norm_num)
  have := exp_nat_le 32
  norm_num at this ⊢; exact this

theorem gain_low : gain (1 / 2 ^ 64) 7.65 ≤ 0.00233 := by
  refine (gain_le (E := 2.7182818286 ^ 29 * 1.3) (S := 10000000) (by norm_num) ?_ (by norm_num) (by norm_num)).trans
    (by norm_num)
  have h1 := exp_nat_le 29
  have h2 : exp (0.26125 : ℝ) ≤ 1.3 := by
    have := Real.exp_bound' (x := 0.26125) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    refine this.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  rw [show (7.65 : ℝ) ^ 2 / 2 = (29 : ℕ) + 0.26125 by norm_num, exp_add]
  gcongr

theorem oneConstant_holds : OneConstant := by
  intro T R D M b₀ w ht h hc hw hw1 hW hk hlo hhi
  have hx := gain_low
  have hx0 := gain_nonneg (1 / 2 ^ 64) 7.65
  have hT := sqrt_nonneg (T : ℝ)
  have hb : 0 ≤ b₀ := by
    by_contra hb
    nlinarith [mul_nonneg (neg_nonneg.2 (not_le.1 hb).le) hT]
  have hd : (0.9787 : ℝ) ^ 2 ≤ discount (256 : ℕ) 49 w := by
    calc (0.9787 : ℝ) ^ 2 = ∏ r, (0.9787 ^ 2 : ℝ) ^ w r := by
          rw [← rpow_sum_of_pos (by norm_num), hw.2.1, rpow_one]
      _ ≤ _ := Finset.prod_le_prod₀ (fun r _ => by positivity) fun r _ =>
          rpow_le_rpow (by norm_num) (by have := hw1 r; push_cast; linarith) (hw.1 r)
  have hs : 0.9787 * √T ≤ √(discount (256 : ℕ) 49 w * T) := by
    refine le_sqrt_of_sq_le ?_
    rw [mul_pow, sq_sqrt (Nat.cast_nonneg T)]; gcongr
  have main := lowerBound_holds T R 256 D M 49 (1 / 2 ^ 64) b₀ 7.65 (7.61 * (b₀ * √T)) w ht h (by norm_num) hc hw hW
    (by norm_num) hk (by norm_num) (by linarith) (by linarith) (by linarith) (by
      have : (7.61 : ℝ) ≤ level 7.65 * 0.9787 := by unfold level; norm_num
      have hL := level_pos (K := 7.65) (by norm_num)
      calc 7.61 * (b₀ * √T) ≤ level 7.65 * 0.9787 * (b₀ * √T) := by gcongr
        _ = level 7.65 * (0.9787 * √T) * b₀ := by ring
        _ ≤ _ := by gcongr)
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [show -(7.37 * T * √T * b₀) = T * -(7.37 * (b₀ * √T)) by ring, exp_nat_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ T
  have h1 : 0 < 1 - gain (1 / 2 ^ 64) 7.65 := by linarith
  rw [div_le_iff₀ (by positivity), show -(7.37 * (b₀ * √T)) = -(7.61 * (b₀ * √T)) + 0.24 * (b₀ * √T) by ring, exp_add,
    mul_assoc]
  refine le_mul_of_one_le_right (exp_pos _).le ?_
  have h2 : (1.0048 : ℝ) ≤ exp (0.24 * (b₀ * √T)) := by linarith [add_one_le_exp (0.24 * (b₀ * √T))]
  calc (1 : ℝ) ≤ 1.0048 * (1 - 0.00233) ^ 2 := by norm_num
    _ ≤ _ := by gcongr

theorem attempts65 {T : ℕ} {D : Type} {M : Model T 11 256 D} (h : Mldsa65 M) (hk : M.KeyFree (1 / 2 ^ 64)) {s κ N : ℝ}
    (hs2 : s ^ 2 ≤ 0.96465 * T) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2) (hκ : κ ≤ level 8 * s * 0.020277) (hN : 0 < N)
    (hc : N ≤ ((∑ i ∈ Finset.range 8, κ ^ i / i.factorial) * (1 - 0.009338) ^ 2) ^ T) :
    M.passHonest ≤ ENNReal.ofReal (1 / N) := by
  have hx := gain_eight
  have hL := level_pos (K := 8) (by norm_num)
  have hs' : s ≤ √(discount (256 : ℕ) 49 weight65 * T) :=
    le_sqrt_of_sq_le (hs2.trans (by gcongr; exact discount65))
  have main := lowerBound_holds T 11 256 D M 49 (1 / 2 ^ 64) 0.020277 8 κ weight65 h.1 h.2.1 (by norm_num)
    (challengesOk65 h) weights65 (wide65 h) (by norm_num) hk (by norm_num) (by linarith) hκ0 hκ2
    (hκ.trans (by gcongr))
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 < 1 - gain (1 / 2 ^ 64) 8 := by linarith
  rw [exp_neg, ← one_div, div_div, div_pow, one_pow]
  refine one_div_le_one_div_of_le hN (hc.trans (pow_le_pow_left₀ (by positivity) ?_ T))
  gcongr
  exact Real.sum_le_exp_of_nonneg hκ0 8

theorem attemptsMldsa65_holds : AttemptsMldsa65 := by
  have e : ∀ N : ℕ, 0 < N → ENNReal.ofReal (1 / (N : ℝ)) = 1 / (N : ℝ≥0∞) := fun N hN => by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  refine fun D => ⟨fun M h hk => ?_, fun M h hk => ?_, fun M h hk => ?_⟩
  · refine (attempts65 h hk (s := 2.9464) (κ := 0.4851) (N := (66 : ℕ)) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) ?_).trans (e 66 (by norm_num)).le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  · refine (attempts65 h hk (s := 3.5412) (κ := 0.5831) (N := (1500 : ℕ)) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) ?_).trans (e 1500 (by norm_num)).le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  · refine (attempts65 h hk (s := 4.0495) (κ := 0.6668) (N := (60000 : ℕ)) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) ?_).trans (e 60000 (by norm_num)).le
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num

end LowerBounds.Reject.Gauss
