import Glaze.Statement.Chain

/-! # Glaze: the figures read off the bound

Powers of two with decimal exponents are bounded by integer powers of rationals, and factors by exponentials. -/
set_option exponentiation.threshold 512
noncomputable section
namespace Glaze.Proof
open Real Glaze Glaze.Terms

theorem bits_pos (x : ℝ) : 0 < bits x := rpow_pos_of_pos two_pos _

theorem bits_add (x y : ℝ) : bits (x + y) = bits x * bits y := by
  rw [bits, bits, bits, neg_add, rpow_add two_pos]

theorem bits_anti {x y : ℝ} (h : x ≤ y) : bits y ≤ bits x :=
  rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg h)

theorem bits_nat (n : ℕ) : bits n = 1 / 2 ^ n := by
  rw [bits, rpow_neg zero_le_two, rpow_natCast, one_div]

theorem bits_lit (n : ℕ) [n.AtLeastTwo] : bits (OfNat.ofNat n) = 1 / 2 ^ (OfNat.ofNat n : ℕ) := bits_nat n

theorem bits_pow (x : ℝ) (k : ℕ) : bits x ^ k = bits (x * k) := by
  rw [bits, bits, ← rpow_natCast, ← rpow_mul zero_le_two, neg_mul]

theorem bits_eq_exp (x : ℝ) : bits x = exp (-x * log 2) := by
  rw [bits, rpow_def_of_pos two_pos, mul_comm]

/-- An upper bound on `2^{-x}` for `x = m/k`. -/
theorem bits_le {x c : ℝ} (k m : ℕ) (hk : k ≠ 0) (hx : x * k = m) (hc : 0 ≤ c) (h : 1 / 2 ^ m ≤ c ^ k) : bits x ≤ c := by
  refine le_of_pow_le_pow_left₀ hk hc ?_
  rwa [bits_pow, hx, bits_nat]

/-- A lower bound on `2^{-x}` for `x = m/k`. -/
theorem le_bits {x c : ℝ} (k m : ℕ) (hk : k ≠ 0) (hx : x * k = m) (h : c ^ k ≤ 1 / 2 ^ m) : c ≤ bits x := by
  refine le_of_pow_le_pow_left₀ hk (bits_pos x).le ?_
  rwa [bits_pow, hx, bits_nat]

theorem bits_80_8 : bits 80.8 ≤ 0.575 / 2 ^ 80 := by
  have h : bits 0.8 ≤ 0.575 := bits_le 5 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (80.8 : ℝ) = 80 + 0.8 by norm_num, bits_add, bits_lit]
  calc (1 : ℝ) / 2 ^ 80 * bits 0.8 ≤ 1 / 2 ^ 80 * 0.575 := by gcongr
    _ = _ := by ring

theorem bits_169_9 : bits 169.9 ≤ 0.536 / 2 ^ 169 := by
  have h : bits 0.9 ≤ 0.536 := bits_le 10 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (169.9 : ℝ) = 169 + 0.9 by norm_num, bits_add, bits_lit]
  calc (1 : ℝ) / 2 ^ 169 * bits 0.9 ≤ 1 / 2 ^ 169 * 0.536 := by gcongr
    _ = _ := by ring

theorem bits_75_78 : bits 75.78 ≤ 0.595 / 2 ^ 75 := by
  have h : bits 0.75 ≤ 0.595 := bits_le 4 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine (bits_anti (x := 75 + 0.75) (by norm_num)).trans ?_
  rw [bits_add, bits_lit]
  calc (1 : ℝ) / 2 ^ 75 * bits 0.75 ≤ 1 / 2 ^ 75 * 0.595 := by gcongr
    _ = _ := by ring

theorem le_bits_130_7 : 0.615 / 2 ^ 130 ≤ bits 130.7 := by
  have h : 0.615 ≤ bits 0.7 := le_bits 10 7 (by norm_num) (by norm_num) (by norm_num)
  rw [show (130.7 : ℝ) = 130 + 0.7 by norm_num, bits_add, bits_lit]
  calc (0.615 : ℝ) / 2 ^ 130 = 1 / 2 ^ 130 * 0.615 := by ring
    _ ≤ _ := by gcongr

theorem bits_129_7 : bits 129.7 = 2 * bits 130.7 := by
  rw [show (130.7 : ℝ) = (1 : ℕ) + 129.7 by norm_num, bits_add, bits_nat]; ring

theorem one_le_es : 1 ≤ es := by rw [es, bits_lit]; norm_num

theorem es_le_two : es ≤ 2 := by rw [es, bits_lit]; norm_num

theorem es_le_exp : es ≤ exp (1 / 2 ^ 108) := by
  refine le_trans ?_ (add_one_le_exp _)
  rw [es, bits_lit]; norm_num

/-- A factor `e^L` and the power `1 - a` cost at most `b` bits at an advantage of at least `2⁻¹⁹²`. -/
theorem power_loss {x a L b : ℝ} (hx : bits 192 ≤ x) (ha : 0 ≤ a) (h : L + 192 * a * log 2 ≤ b * log 2) :
    exp L * x ^ (1 - a) ≤ (2 : ℝ) ^ b * x := by
  have x0 : 0 < x := (bits_pos _).trans_le hx
  have hl : -192 * log 2 ≤ log x := by
    rw [le_log_iff_exp_le x0, ← bits_eq_exp]; exact hx
  rw [rpow_sub x0, rpow_one, rpow_def_of_pos x0, rpow_def_of_pos two_pos, div_eq_mul_inv, ← exp_neg, mul_comm x,
    ← mul_assoc, ← exp_add]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_right hl ha]

variable {t : Terms}

theorem samplerLoss_le (h : t.OnRows) : t.samplerLoss ≤ 0.016 := by
  obtain ⟨-, hh, ha, -⟩ := h
  have ha' : (t.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have hh' : (t.hmax : ℝ) ≤ 7 := by exact_mod_cast hh
  have hc : (t.hmax.choose 2 : ℝ) ≤ 21 := by exact_mod_cast (Nat.choose_le_choose 2 hh).trans_eq (by decide)
  have b1 := bits_80_8
  have b2 : bits 105.1 ≤ 1 / 2 ^ 105 := (bits_anti (x := 105) (by norm_num)).trans_eq (bits_lit _)
  have b3 : bits 73.9 ≤ 1 / 2 ^ 73 := (bits_anti (x := 73) (by norm_num)).trans_eq (bits_lit _)
  have p1 := (bits_pos 80.8).le
  have p2 := (bits_pos 105.1).le
  calc t.samplerLoss ≤ 2 ^ 72 * 7 * (0.575 / 2 ^ 80) + 2 ^ 72 * 21 * 1280 * (1 / 2 ^ 105) + 1 / 2 ^ 73 := by
        unfold samplerLoss; gcongr
    _ ≤ 0.016 := by norm_num

theorem factor_le (h : t.OnRows) : t.factor ≤ exp 0.3 := by
  obtain ⟨hT, hh, ha, hs, -, -, -, hα, hZ, hQ, e0, e1, hg⟩ := h
  have ha' : (t.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have hs' : (t.Qs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hs
  have hh' : (t.hmax : ℝ) ≤ 7 := by exact_mod_cast hh
  have hT' : (t.T : ℝ) ≤ 20 := by exact_mod_cast hT
  have z : t.Z ^ t.Qa ≤ exp 0.274 := by
    calc t.Z ^ t.Qa ≤ exp (t.Z - 1) ^ t.Qa := by
          gcongr; linarith [add_one_le_exp (t.Z - 1)]
      _ = exp (t.Qa * (t.Z - 1)) := (exp_nat_mul _ _).symm
      _ ≤ _ := exp_le_exp.2 hQ
  have s : es ^ ((2 * t.T + 2) * t.Qa) ≤ exp ((2 * 20 + 2) * 2 ^ 72 * (1 / 2 ^ 108)) := by
    calc es ^ ((2 * t.T + 2) * t.Qa) ≤ exp (1 / 2 ^ 108) ^ ((2 * t.T + 2) * t.Qa) :=
          pow_le_pow_left₀ (zero_le_one.trans one_le_es) es_le_exp _
      _ = exp ((((2 * t.T + 2) * t.Qa : ℕ) : ℝ) * (1 / 2 ^ 108)) := (exp_nat_mul _ _).symm
      _ ≤ _ := by push_cast; gcongr
  have e2 : t.ε ^ 2 ≤ 1 / 2 ^ 81 := by
    refine (pow_le_pow_left₀ e0 e1 2).trans_eq ?_
    rw [bits_pow, show (40.5 : ℝ) * (2 : ℕ) = 81 by norm_num, bits_lit]
  have r : t.rippleLoss ≤ 2 ^ 64 * (0.51 * 5975 * (1 / 2 ^ 81) + 3 * 7 * (2 : ℝ)⁻¹ ^ 77) := by
    unfold rippleLoss releasePrice; rw [hα]; gcongr
  rw [bits_lit] at hg
  have es0 : 0 ≤ es := zero_le_one.trans one_le_es
  calc t.factor ≤ exp 0.274 * exp ((2 * 20 + 2) * 2 ^ 72 * (1 / 2 ^ 108)) *
        exp (2 ^ 64 * (0.51 * 5975 * (1 / 2 ^ 81) + 3 * 7 * (2 : ℝ)⁻¹ ^ 77) + 1 / 2 ^ 16) := by
        unfold factor; gcongr
    _ ≤ exp 0.3 := by
        rw [← exp_add, ← exp_add]; exact exp_le_exp.2 (by norm_num)

theorem loss : Loss := by
  intro t h
  refine ⟨samplerLoss_le h, fun x hx => ⟨?_, ?_⟩⟩
  · have x0 : 0 < x := (bits_pos _).trans_le hx
    have hα : t.α = 5975 := h.2.2.2.2.2.2.2.1
    refine le_trans (mul_le_mul_of_nonneg_right (factor_le h) (rpow_nonneg x0.le _)) ?_
    rw [hα]
    exact power_loss hx (by norm_num) (by linarith [log_two_gt_d9])
  · refine power_loss hx (bits_pos _).le ?_
    rw [bits_lit]
    linarith [log_two_gt_d9, samplerLoss_le h]

theorem eta_lt (h : t.OnRows) : t.η < 1.0003 := by
  have hr : (t.Qrun : ℝ) ≤ 2 ^ 64 := by exact_mod_cast h.2.2.2.2.1
  have p := (bits_pos 75.78).le
  have y : t.Qrun * bits 75.78 ≤ 2 ^ 64 * (0.595 / 2 ^ 75) := by gcongr; exact bits_75_78
  refine (exp_le_exp.2 y).trans_lt ?_
  refine (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans_lt (by norm_num)

theorem smallTerms : SmallTerms := by
  intro t h
  refine ⟨eta_lt h, ?_, ?_⟩
  · obtain ⟨hT, hh, ha, -, -, hq, hP, -⟩ := h
    have ha' : (t.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
    have hq' : (t.Qh : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hq
    have hh' : (t.hmax : ℝ) ≤ 7 := by exact_mod_cast hh
    have hT' : (t.T : ℝ) ≤ 20 := by exact_mod_cast hT
    have b1 : bits 6000 ≤ 1 / 2 ^ 400 := (bits_anti (x := 400) (by norm_num)).trans_eq (bits_lit _)
    have b2 := bits_169_9
    have p1 := (bits_pos 6000).le
    have p2 := (bits_pos 169.9).le
    have s0 : 0 ≤ es := zero_le_one.trans one_le_es
    have s2 := es_le_two
    unfold mid post ε₂
    rw [hP, bits_lit 165, bits_lit 212, bits_lit 221, bits_lit 90]
    calc _ ≤ ((7 : ℝ) + 1) * (2 ^ 72 * 2 * (2 ^ 180 + 64 * 2 ^ 72) * (1 / 2 ^ 400)) +
          2 ^ 72 * (7 * (1 / 2 ^ 165) + 1 / 2 ^ 212) + (2 ^ 72 * (1 / 2 ^ 221) + 1 / 2 ^ 165) +
          2 ^ 72 * (1 / ((240 * 8380417 * 2 ^ 13 + 1 : ℕ) : ℝ) ^ 4 + 20 * (0.536 / 2 ^ 169)) := by gcongr
      _ ≤ _ := by norm_num
  · have e := (eta_lt h).le
    have hP : t.P = 240 * 8380417 * 2 ^ 13 + 1 := h.2.2.2.2.2.2.1
    have b := le_bits_130_7
    have : t.η * (2 / (t.P : ℝ) ^ 3 + bits 169) ≤ 0.615 / 2 ^ 130 := by
      rw [hP, bits_lit]
      calc _ ≤ 1.0003 * (2 / ((240 * 8380417 * 2 ^ 13 + 1 : ℕ) : ℝ) ^ 3 + 1 / 2 ^ 169) := by gcongr
        _ ≤ _ := by norm_num
    rw [bits_129_7]; linarith

end Glaze.Proof
