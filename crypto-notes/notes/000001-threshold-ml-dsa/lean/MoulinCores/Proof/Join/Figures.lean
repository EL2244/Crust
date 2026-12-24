import MoulinCores.Statement.Claims

/-! # Bounds on the factors of the theorem -/
noncomputable section
namespace MoulinCores.Join
open Real

theorem bits_pos (x : ℝ) : 0 < bits x := rpow_pos_of_pos two_pos _
theorem bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by
  rw [bits, rpow_neg two_pos.le, rpow_natCast, one_div]
theorem bits_add (x : ℝ) (n : ℕ) : bits (x + n) = bits x / 2 ^ n := by
  rw [bits, bits, neg_add, rpow_add two_pos, rpow_neg two_pos.le (n : ℝ), rpow_natCast, div_eq_mul_inv]
theorem bits_ofNat (n : ℕ) [n.AtLeastTwo] : bits (OfNat.ofNat n) = 1 / 2 ^ (OfNat.ofNat n : ℕ) := bits_nat n
/-- A bound on `2^(-a/b)` from a bound on its power `b`. -/
theorem bits_le {x r : ℝ} (a b : ℕ) (hb : b ≠ 0) (hx : x * b = a) (hr : 0 ≤ r) (h : 1 / 2 ^ a ≤ r ^ b) : bits x ≤ r := by
  refine (pow_le_pow_iff_left₀ (bits_pos x).le hr hb).1 (le_trans (le_of_eq ?_) h)
  rw [← bits_nat, bits, bits, ← rpow_natCast, ← rpow_mul two_pos.le, neg_mul, hx]
theorem bits_half : bits 0.5 ≤ 0.70711 := bits_le 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem bits_seven : bits 0.7 ≤ 0.6156 := bits_le 7 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem one_le_smoothFactor : 1 ≤ smoothFactor := by
  rw [smoothFactor, bits_ofNat]; norm_num
theorem smoothFactor_pow_le (n : ℕ) : smoothFactor ^ n ≤ exp (n / 2 ^ 108) := by
  have h : smoothFactor ≤ exp (1 / 2 ^ 108) := le_trans (by rw [smoothFactor, bits_ofNat]; norm_num) (add_one_le_exp _)
  calc smoothFactor ^ n ≤ exp (1 / 2 ^ 108) ^ n := pow_le_pow_left₀ (zero_le_one.trans one_le_smoothFactor) h n
    _ = _ := by rw [← exp_nat_mul, mul_one_div]
theorem smoothFactor_pow_le_two {n : ℕ} (hn : n ≤ 2 ^ 67) : smoothFactor ^ n ≤ 2 := by
  have h : (n : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hn
  refine (smoothFactor_pow_le n).trans ((exp_le_exp.2 (?_ : _ ≤ log 2)).trans_eq (exp_log two_pos))
  have := log_two_gt_d9
  have : (n : ℝ) / 2 ^ 108 ≤ 2 ^ 67 / 2 ^ 108 := by gcongr
  norm_num at *; linarith
/-- A factor of at least one under a power of at most one. -/
theorem mul_rpow_le {s x θ : ℝ} (hs : 1 ≤ s) (hx : 0 ≤ x) (h1 : θ ≤ 1) : (s * x) ^ θ ≤ s * x ^ θ := by
  rw [mul_rpow (zero_le_one.trans hs) hx]
  exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le hs h1).trans_eq (rpow_one s)) (rpow_nonneg hx _)

theorem level_ge {k : ℕ} (hk : Scale k) : 0.08286 ≤ level k := by
  rcases hk with rfl | rfl | rfl <;> norm_num [level, stepSize]
/-- The loss of `2^65` tests at the order 1,024. -/
theorem loss_le {k : ℕ} (hk : Scale k) : loss k 1024 ≤ 0.127 / 2 ^ 65 := by
  have b81 : bits 81.5 ≤ 0.70711 / 2 ^ 81 := by
    rw [show (81.5 : ℝ) = 0.5 + (81 : ℕ) by norm_num, bits_add]; gcongr; exact bits_half
  have b41 : bits 41.5 ≤ 0.70711 / 2 ^ 41 := by
    rw [show (41.5 : ℝ) = 0.5 + (41 : ℕ) by norm_num, bits_add]; gcongr; exact bits_half
  have b69 : bits 69.5 ≤ 0.70711 / 2 ^ 69 := by
    rw [show (69.5 : ℝ) = 0.5 + (69 : ℕ) by norm_num, bits_add]; gcongr; exact bits_half
  have b68 : bits 68.7 ≤ 0.6156 / 2 ^ 68 := by
    rw [show (68.7 : ℝ) = 0.7 + (68 : ℕ) by norm_num, bits_add]; gcongr; exact bits_seven
  have hl := level_ge hk
  have hp : exp (-level k + bits 17) ≤ 0.9206 := by
    have h1 : exp (-level k + bits 17) ≤ exp (-0.08285) := exp_le_exp.2 (by rw [bits_ofNat]; norm_num at hl ⊢; linarith)
    have h2 := quadratic_le_exp_of_nonneg (x := 0.08285) (by norm_num)
    refine h1.trans ?_
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) h2
  have p0 := exp_pos (-level k + bits 17)
  simp only [loss, testError]
  generalize exp (-level k + bits 17) = p at hp p0
  have hq : p / (2 * (1 - p)) ≤ 5.8 := by rw [div_le_iff₀ (by linarith)]; linarith
  have q0 : 0 ≤ p / (2 * (1 - p)) := div_nonneg p0.le (by linarith)
  have he : bits 41.5 + bits 69.5 + 2 * bits 68.7 + bits 100 ≤ 0.70712 / 2 ^ 41 := by
    rw [bits_ofNat 100]; norm_num at *; linarith
  have e0 : 0 ≤ bits 41.5 + bits 69.5 + 2 * bits 68.7 + bits 100 := by
    have := bits_pos 41.5; have := bits_pos 69.5; have := bits_pos 68.7; have := bits_pos 100; positivity
  calc _ ≤ (1.01 : ℝ) * (2 * 1024 * (0.70711 / 2 ^ 81) + 0.6156 / 2 ^ 68 + 1024 * (0.70712 / 2 ^ 41) ^ 2 * (1 + 5.8)) := by gcongr
    _ ≤ _ := by norm_num
/-- The factor at the caps is at most `2^0.185`. -/
theorem factor_le {k Q T : ℕ} (hk : Scale k) (hQ : Q ≤ 2 ^ 67) (hT : T ≤ 2 ^ 65) :
    smoothFactor ^ (3 * Q) * exp (T * loss k 1024) ≤ 2 ^ (0.185 : ℝ) := by
  have h : (Q : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hQ
  have h' : (T : ℝ) ≤ 2 ^ 65 := by exact_mod_cast hT
  have h1 : (T : ℝ) * loss k 1024 ≤ 0.127 :=
    calc (T : ℝ) * loss k 1024 ≤ T * (0.127 / 2 ^ 65) := mul_le_mul_of_nonneg_left (loss_le hk) (Nat.cast_nonneg _)
      _ ≤ 2 ^ 65 * (0.127 / 2 ^ 65) := by gcongr
      _ = _ := by norm_num
  have h2 : ((3 * Q : ℕ) : ℝ) / 2 ^ 108 ≤ 3 * 2 ^ 67 / 2 ^ 108 := by push_cast; gcongr
  calc _ ≤ exp (((3 * Q : ℕ) : ℝ) / 2 ^ 108) * exp (T * loss k 1024) := by gcongr; exact smoothFactor_pow_le _
    _ ≤ _ := by
      rw [← exp_add, rpow_def_of_pos two_pos]
      have := log_two_gt_d9
      refine exp_le_exp.2 ?_
      norm_num at *; linarith
/-- From `2^-a` on, the power `1 - 1/1024` costs at most `a/1024` bits. -/
theorem power_le {y a : ℝ} (hy : 0 ≤ y) : y ^ (1 - 1 / 1024 : ℝ) ≤ 2 ^ (a / 1024) * max y (bits a) := by
  have m0 : 0 < max y (bits a) := lt_max_of_lt_right (bits_pos a)
  calc _ ≤ max y (bits a) ^ (1 - 1 / 1024 : ℝ) := rpow_le_rpow hy (le_max_left ..) (by norm_num)
    _ = max y (bits a) ^ (-(1 / 1024) : ℝ) * max y (bits a) := by rw [← rpow_add_one m0.ne']; congr 1; ring
    _ ≤ bits a ^ (-(1 / 1024) : ℝ) * max y (bits a) :=
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos (bits_pos a) (le_max_right ..) (by norm_num)) m0.le
    _ = _ := by rw [bits, ← rpow_mul two_pos.le]; congr 2; ring

end MoulinCores.Join
