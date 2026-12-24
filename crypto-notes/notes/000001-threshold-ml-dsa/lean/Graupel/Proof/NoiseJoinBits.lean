import Graupel.Statement.Circuit.Follows
noncomputable section
namespace Graupel.Proof.Noise
open Finset Real

theorem le_rpow {x e : ℝ} (q : ℕ) (p : ℤ) (hq : q ≠ 0) (he : e * q = p) (h : x ^ q ≤ 2 ^ p) : x ≤ 2 ^ e :=
  le_of_pow_le_pow_left₀ hq (by positivity) (by rwa [← rpow_natCast (2 ^ e), ← rpow_mul two_pos.le, he, rpow_intCast])
theorem ratio_le {e : ℝ} (a b p q : ℕ) (hq : q ≠ 0) (he : e * q = -p) (hb : 0 < b) (h : a ^ q * 2 ^ p ≤ b ^ q) :
    (a / b : ℝ) ≤ 2 ^ e := le_rpow q (-p) hq (by rw [he]; push_cast; rfl) (by
  rw [div_pow, zpow_neg, zpow_natCast, div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact_mod_cast h)
theorem float_eq (b s : ℕ) (h : max (b / 2 ^ 52) 1 + s = 1075) : float b = mantissa b / (2 ^ s : ℕ) := by
  rw [float, show ((max (b / 2 ^ 52) 1 : ℕ) - 1075 : ℤ) = -s by omega, zpow_neg, zpow_natCast, div_eq_mul_inv]; push_cast; rfl
theorem mantissa_le (b : ℕ) : mantissa b ≤ 2 ^ 53 := by unfold mantissa; split_ifs <;> omega
theorem float_nonneg (b : ℕ) : 0 ≤ float b := by unfold float; positivity
theorem float_mono {b c : ℕ} (h : b ≤ c) (big : 2 ≤ c / 2 ^ 52) : float b ≤ float c := by
  have top : max (c / 2 ^ 52) 1 = c / 2 ^ 52 := by omega
  rcases (Nat.div_le_div_right (c := 2 ^ 52) h).eq_or_lt with e | l
  · unfold float
    rw [e]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)
    unfold mantissa; rw [e]; omega
  · have m : (2 : ℝ) ^ 52 ≤ mantissa c := by
      exact_mod_cast (show 2 ^ 52 ≤ mantissa c by unfold mantissa; rw [if_pos (by omega)]; omega)
    have m' : (mantissa b : ℝ) ≤ 2 ^ 52 * 2 := by exact_mod_cast (mantissa_le b).trans (by norm_num)
    have z : (2 : ℝ) * 2 ^ ((max (b / 2 ^ 52) 1 : ℕ) - 1075 : ℤ) ≤ 2 ^ ((max (c / 2 ^ 52) 1 : ℕ) - 1075 : ℤ) := by
      rw [mul_comm, ← zpow_add_one₀ two_ne_zero]
      exact zpow_le_zpow_right₀ one_le_two (by omega)
    unfold float
    exact (mul_le_mul_of_nonneg_right m' (by positivity)).trans
      ((mul_assoc ..).trans_le (mul_le_mul m z (by positivity) (by positivity)))
theorem float_steps {b : ℕ} (h : b ≤ 0x3866A09E667F3BCC) : float b ≤ steps b * 2 ^ (-170 : ℤ) := by
  have small : max (b / 2 ^ 52) 1 ≤ 905 := by omega
  obtain ⟨s, hs⟩ : ∃ s, 905 - max (b / 2 ^ 52) 1 = s := ⟨_, rfl⟩
  have up : mantissa b ≤ steps b * 2 ^ s := by
    unfold steps
    simp only [hs]
    have := Nat.div_add_mod (mantissa b + 2 ^ s - 1) (2 ^ s)
    have := Nat.mod_lt (mantissa b + 2 ^ s - 1) (Nat.two_pow_pos s)
    rw [mul_comm]; omega
  unfold float
  refine (mul_le_mul_of_nonneg_right (show (mantissa b : ℝ) ≤ steps b * 2 ^ s by exact_mod_cast up) (by positivity)).trans_eq ?_
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  congr 2; omega
theorem verdict : Verdict := fun b ⟨u, head, hot, x, all⟩ => by
  refine ⟨(float_mono u (by norm_num)).trans ((float_eq _ 157 (by norm_num)).trans_le
      (ratio_le _ _ 1043 10 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))),
    (float_mono head (by norm_num)).trans ((float_eq _ 173 (by norm_num)).trans_le
      (ratio_le _ _ 241 2 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))),
    (float_mono hot (by norm_num)).trans ((float_eq _ 175 (by norm_num)).trans_le
      (ratio_le _ _ 123 1 (by norm_num) (by norm_num) (by norm_num) (by decide +kernel))), ?_⟩
  refine (sum_le_sum fun j _ => pow_le_pow_left₀ (float_nonneg _) (float_steps (x j)) 2).trans ?_
  simp only [mul_pow, ← sum_mul]
  rw [← rpow_natCast (2 ^ _), ← rpow_natCast (2 ^ (-121.5 : ℝ)), ← rpow_mul two_pos.le,
    show (-121.5 : ℝ) * (2 : ℕ) = (-243 : ℤ) by norm_num, rpow_intCast, rpow_natCast]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ (2 : ℝ) ^ 97 by exact_mod_cast all) (by positivity)).trans_eq (by norm_num)
theorem gamma_share : |(roundedQuotient P4 : ℝ) - Q / P4| * 2 ^ (26.9 : ℝ) + 35.4 * 42200 ≤ 2 ^ (-142 : ℝ) * Q := by
  have a : (2 : ℝ) ^ (26.9 : ℝ) ≤ 125230000 := le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by norm_num) (by
    rw [← rpow_natCast (2 ^ _), ← rpow_mul two_pos.le, show (26.9 : ℝ) * (10 : ℕ) = (269 : ℕ) by norm_num, rpow_natCast]
    exact_mod_cast (by decide +kernel : 2 ^ 269 ≤ 125230000 ^ 10))
  have q : Q = 164050502856966476885512268697044973636617432048641 := by decide +kernel
  have b : |(roundedQuotient P4 : ℝ) - Q / P4| ≤ 0.2115 := by
    rw [abs_le]; unfold roundedQuotient; rw [q]; norm_num
  have c : (27990000 / Q : ℝ) ≤ 2 ^ (-142 : ℝ) := by
    exact_mod_cast ratio_le (e := -142) 27990000 Q 142 1 (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)
  have pos : (0 : ℝ) < Q := by rw [q]; norm_num
  have := mul_le_mul b a (by positivity) (by norm_num)
  exact le_trans (by linarith) ((div_le_iff₀ pos).1 c)
end Graupel.Proof.Noise
