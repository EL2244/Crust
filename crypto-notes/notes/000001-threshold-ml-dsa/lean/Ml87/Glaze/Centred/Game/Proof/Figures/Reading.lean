import Ml87.Glaze.Centred.Game.Statement.Figures
import Ml87.Glaze.Steps.Proof.Figures
-- A copy of `Glaze.Centred.Game.Proof.Figures.Reading` at the constants of ML-DSA-87.
/-! # The bound at the caps -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Qty
open Real JointTest Numbers

theorem es_mem : 1 ≤ es ∧ es ≤ 1 + 1 / 2 ^ 108 := by rw [es, smoothFactor]; norm_num
theorem es_pow (k : ℕ) : es ^ k ≤ exp (k * (1 / 2 ^ 108)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans es_mem.1) (es_mem.2.trans (by linarith [add_one_le_exp (1 / 2 ^ 108 : ℝ)])) k

variable {n : Numbers} {m : ℕ}
theorem small_le (h : n.AtCaps) (hm : m ≤ 9) : n.small m ≤ 9.2 * n.Qa / 2 ^ 169 + 2⁻¹ ^ 285 + 3 * n.calls ^ 2 / 2 ^ 513 + 46 * n.calls / 2 ^ 256 := by
  obtain ⟨⟨-, ht, hf, hl, -⟩, ha, -, -, hL, hc, -⟩ := h
  replace ha : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  replace hL : (n.L : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hL
  replace hc : (n.calls : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hc
  have m7 : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  have ch : (m.choose 2 : ℝ) ≤ 36 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans_eq (by decide)
  have e0 := zero_le_one.trans es_mem.1
  have e1 : es ≤ 1.01 := es_mem.2.trans (by norm_num)
  have em : es ^ m ≤ 1.01 ^ 9 := (pow_le_pow_right₀ es_mem.1 hm).trans (pow_le_pow_left₀ e0 e1 9)
  have f : freshTerm (n.figures m) n.counts n.calls n.moves ≤
      (2 ^ 180 + 2 ^ 13 * (2 ^ 16 + 2) * (2 ^ 5 * 2 ^ 72 + 1 + 2)) * 2 ^ 72 * 1.01 / 2 ^ 560 := by
    simp only [freshTerm, Numbers.figures, Numbers.counts, moves, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    refine div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have a : (m + 1 + m.choose 2) * (n.calls : ℝ) / 2 ^ 256 ≤ 46 * n.calls / 2 ^ 256 := by gcongr; linarith
  have b : (m + 1) * (2⁻¹ ^ 290 + freshTerm (n.figures m) n.counts n.calls n.moves) ≤ (9 + 1) * (2⁻¹ ^ 290 + 2⁻¹ ^ 290) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right (f.trans (show _ ≤ 2⁻¹ ^ 290 by norm_num)) _) (by positivity)).trans (by gcongr)
  have c : n.Qa * (m * (n.long + es ^ 2 * n.fail) + es ^ m * n.tail) ≤
      n.Qa * (9 * (2⁻¹ ^ 185 + 1.01 ^ 2 * 2⁻¹ ^ 169) + 1.01 ^ 9 * 2⁻¹ ^ 212) := by
    rw [ht, hf, hl]; gcongr
  have d : n.Qa * (9 * (2⁻¹ ^ 185 + 1.01 ^ 2 * 2⁻¹ ^ 169) + 1.01 ^ 9 * 2⁻¹ ^ 212 : ℝ) ≤ 9.2 * n.Qa / 2 ^ 169 := by
    rw [mul_comm 9.2, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) n.Qa.cast_nonneg
  have e : ((9 + 1) * (2⁻¹ ^ 290 + 2⁻¹ ^ 290) : ℝ) ≤ 2⁻¹ ^ 285 := by norm_num
  rw [small]; linarith

theorem loop_mem (h : 57000 ≤ n.L) (hm : m ≤ 9) :
    1 ≤ loopFactor (n.figures m) n.L ∧ loopFactor (n.figures m) n.L ≤ exp (11 * (1 / 2 ^ 108) + 0.88 / 2 ^ 80) := by
  have hL : (57000 : ℝ) ≤ n.L := by exact_mod_cast h
  have m7 : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  have e : exp (-n.L / 1025) ≤ 0.87 / 2 ^ 80 := by
    have a : exp (-n.L / 1025) ≤ exp (-0.15) / exp ((80 : ℕ) * log 2) := by
      rw [← exp_sub]; exact exp_le_exp.2 (by push_cast; linarith [log_two_lt_d9])
    rw [exp_nat_mul, exp_log two_pos] at a
    refine a.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [exp_neg]; exact inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) (add_one_le_exp 0.15))
  have p : 0 < 1 - exp (-n.L / 1025) := by linarith [show (0.87 : ℝ) / 2 ^ 80 < 1 by norm_num]
  have s : loopFactor (n.figures m) n.L = es ^ (m + 2) / (1 - exp (-n.L / 1025)) := rfl
  rw [s]
  constructor
  · rw [le_div_iff₀ p]; linarith [one_le_pow₀ (n := m + 2) es_mem.1, exp_pos (-n.L / 1025 : ℝ)]
  · rw [exp_add, div_eq_mul_inv]
    refine mul_le_mul ((es_pow _).trans (exp_le_exp.2 (by push_cast; gcongr; linarith))) ?_ (inv_pos.2 p).le (exp_pos _).le
    refine le_trans ?_ (add_one_le_exp _)
    exact (inv_anti₀ (by norm_num) (sub_le_sub_left e 1)).trans (by norm_num)

/-- All factors of the bound. -/
theorem factors_le (h : n.AtCaps) (hm : m ≤ 9) :
    (n.Z * es ^ m) ^ n.Qa * exp (n.Qs * n.price m) * loopFactor (n.figures m) n.L ^ n.Qa ≤ exp 0.26 := by
  obtain ⟨⟨hZ, -, -, -, hα⟩, ha, hs, hL, -⟩ := h
  replace ha : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  replace hs : (n.Qs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hs
  have m7 : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  have e0 := zero_le_one.trans es_mem.1
  have z : n.Z * es ^ m ≤ exp (0.23 / 2 ^ 72 + 9 * (1 / 2 ^ 108)) := by
    rw [exp_add, hZ]
    exact mul_le_mul (by linarith [add_one_le_exp (0.23 / 2 ^ 72 : ℝ)]) ((es_pow m).trans (by gcongr)) (by positivity) (exp_pos _).le
  have z := pow_le_pow_left₀ (by rw [hZ]; positivity) z n.Qa
  have l := pow_le_pow_left₀ (zero_le_one.trans (loop_mem hL hm).1) (loop_mem hL hm).2 n.Qa
  have r : ((2 : ℝ) ^ (-40.5 : ℝ)) ^ 2 = 1 / 2 ^ 81 := by
    have := Proof.bits_pow 40.5 2
    rwa [show (40.5 : ℝ) * (2 : ℕ) = 81 by norm_num, Proof.bits_lit] at this
  have p : n.Qs * n.price m ≤ 2 ^ 64 * (0.51 * 5975 * (1 / 2 ^ 81) + 3 * 9 * (2 : ℝ)⁻¹ ^ 77) := by
    rw [price, releasePrice, hα, r]; gcongr
  rw [← exp_nat_mul] at z l
  refine (mul_le_mul (mul_le_mul z (exp_le_exp.2 p) (exp_pos _).le (exp_pos _).le) l
    (pow_nonneg (zero_le_one.trans (loop_mem hL hm).1) _) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.2 (le_trans (b := 2 ^ 72 * (0.23 / 2 ^ 72 + 9 * (1 / 2 ^ 108)) +
    2 ^ 64 * (0.51 * 5975 * (1 / 2 ^ 81) + 3 * 9 * (2 : ℝ)⁻¹ ^ 77) + 2 ^ 72 * (11 * (1 / 2 ^ 108) + 0.88 / 2 ^ 80)) (by gcongr) (by norm_num))

/-- **The bound at the caps.** -/
theorem reading : Reading := fun n m x₀ h hm hx₀ hs => by
  rw [bound]
  have hx : 0 ≤ x₀ + n.Qa * n.spill := by positivity
  generalize x₀ + n.Qa * n.spill = x at hx ⊢
  have s := small_le h hm
  have f := factors_le h hm
  obtain ⟨⟨hZ, -, -, -, hα⟩, ha, -, hL, hL', -, hR⟩ := h
  replace ha : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  replace hL' : (n.L : ℝ) ≤ 2 ^ 16 := by exact_mod_cast hL'
  have e0 := zero_le_one.trans es_mem.1
  have l := one_le_pow₀ (n := n.Qa) (loop_mem hL hm).1
  set F := loopFactor (n.figures m) n.L ^ n.Qa
  set y := max (2⁻¹ ^ 192) (x + (n.calls + 2 ^ 102 : ℝ) ^ 2 / 2 ^ 513)
  have y0 : 0 < y := lt_max_of_lt_left (by positivity)
  have a : x + (n.calls + 2 ^ 8 * (n.L + 2) * n.moves + 4 : ℝ) ^ 2 / 2 ^ 513 ≤ y := by
    refine le_max_of_le_right ?_
    have : (2 ^ 8 * (n.L + 2) * n.moves + 4 : ℝ) ≤ 2 ^ 102 := by
      rw [moves]; push_cast
      exact le_trans (b := 2 ^ 8 * (2 ^ 16 + 2) * (32 * 2 ^ 72 + 1) + 4) (by gcongr) (by norm_num)
    rw [add_assoc (n.calls : ℝ)]
    exact add_le_add_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg n.calls.cast_nonneg (add_nonneg
      (mul_nonneg (by positivity) n.moves.cast_nonneg) (by norm_num))) (add_le_add_right this _) 2) (pow_nonneg zero_le_two _)) _
  have b : (F * n.R * (x + (n.calls + 2 ^ 8 * (n.L + 2) * n.moves + 4 : ℝ) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α) ≤
      F * n.R * y ^ (1 - 1 / 5975 : ℝ) := by
    have k : 1 ≤ F * n.R := one_le_mul_of_one_le_of_one_le l hR
    rw [hα]
    refine (rpow_le_rpow (mul_nonneg (by positivity) (add_nonneg hx (div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _))))
      (mul_le_mul_of_nonneg_left a (by positivity)) (by norm_num)).trans ?_
    rw [mul_rpow (by positivity) y0.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le k (by norm_num)) (by positivity)
  have c := Proof.power_loss (x := y) (a := 1 / 5975) (L := 0.26) (b := 0.41)
    (by rw [Proof.bits_lit, one_div, ← inv_pow]; exact le_max_left ..) (by norm_num) (by linarith [log_two_gt_d9])
  refine add_le_add s ((mul_le_mul_of_nonneg_left b (by rw [hZ]; positivity)).trans ?_)
  rw [mul_assoc F, ← mul_assoc, mul_right_comm _ n.R y, mul_comm n.R, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right f (by positivity)).trans c) (by positivity)

end Glaze.Game.Qty
