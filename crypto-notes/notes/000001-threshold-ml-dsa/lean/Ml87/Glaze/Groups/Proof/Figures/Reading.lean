import Ml87.Glaze.Steps.Proof.Figures
import Ml87.Glaze.Groups.Statement.Figures
-- A copy of `Ml87.Glaze.Joined.Proof.Figures.Reading` for keys on small groups.
/-! # The bound at the caps -/
set_option exponentiation.threshold 600
noncomputable section
namespace Glaze.Game.Joined.Qty
open Real JointTest Numbers

theorem es_mem : 1 ≤ es ∧ es ≤ 1 + 1 / 2 ^ 108 := by rw [es, smoothFactor]; norm_num
theorem es_pow (k : ℕ) : es ^ k ≤ exp (k * (1 / 2 ^ 108)) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (zero_le_one.trans es_mem.1) (es_mem.2.trans (by linarith [add_one_le_exp (1 / 2 ^ 108 : ℝ)])) k

variable {n : Numbers} {m : ℕ}
theorem small_le (h : n.AtCaps) (hm : m ≤ 9) : n.small m ≤ 9.1 * n.Qa / 2 ^ 161 + 2⁻¹ ^ 215 + n.calls ^ 2 / 2 ^ 508 + 46 * n.calls / 2 ^ 256 := by
  obtain ⟨⟨-, ht, hf, r0, r1⟩, ⟨-, hL, -⟩, ha, -, hc⟩ := h
  replace ha : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  replace hL : (n.L : ℝ) ≤ 2 ^ 24 := by rw [hL]; norm_num
  replace hc : (n.calls : ℝ) ≤ 2 ^ 180 := by exact_mod_cast hc
  have m7 : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  have ch : (m.choose 2 : ℝ) ≤ 36 := by exact_mod_cast (Nat.choose_le_choose 2 hm).trans_eq (by decide)
  have e0 := zero_le_one.trans es_mem.1
  have e1 : es ≤ 1.001 := es_mem.2.trans (by norm_num)
  have em : es ^ m ≤ 1.001 ^ 9 := (pow_le_pow_right₀ es_mem.1 hm).trans (pow_le_pow_left₀ e0 e1 9)
  have f : freshTerm (n.figures m) n.counts n.calls n.moves ≤
      (2 ^ 180 + 2 ^ 21 * (2 ^ 24 + 2) * (2 ^ 5 * 2 ^ 72 + 1 + 2)) * 2 ^ 72 * 1.001 / 2 ^ 560 := by
    simp only [freshTerm, Numbers.figures, Numbers.counts, moves, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    refine div_le_div₀ (by positivity) (by gcongr) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have a : (m + 1 + m.choose 2) * (n.calls : ℝ) / 2 ^ 256 ≤ 46 * n.calls / 2 ^ 256 := by gcongr; linarith
  have b : (m + 1) * (2⁻¹ ^ 290 + freshTerm (n.figures m) n.counts n.calls n.moves) ≤ (9 + 1) * (2⁻¹ ^ 290 + 2⁻¹ ^ 300) :=
    (mul_le_mul_of_nonneg_left (add_le_add_right (f.trans (show _ ≤ 2⁻¹ ^ 300 by norm_num)) _) (by positivity)).trans (by gcongr)
  have p : 1 / (prime : ℝ) ^ 4 ≤ 1 / (2 ^ 43) ^ 4 := by
    have : (2 ^ 43 : ℝ) ≤ prime := by norm_num [prime]
    gcongr
  have c : n.Qa * (1 / (prime : ℝ) ^ 4 + m * es ^ 2 * n.fail + es ^ m * (n.tail + n.rare)) ≤
      n.Qa * (1 / (2 ^ 43) ^ 4 + 9 * 1.001 ^ 2 * 2⁻¹ ^ 161 + 1.001 ^ 9 * (2⁻¹ ^ 191 + 2⁻¹ ^ 191)) := by
    rw [ht, hf]; gcongr
  have d : n.Qa * (1 / (2 ^ 43) ^ 4 + 9 * 1.001 ^ 2 * 2⁻¹ ^ 161 + 1.001 ^ 9 * (2⁻¹ ^ 191 + 2⁻¹ ^ 191) : ℝ) ≤ 9.1 * n.Qa / 2 ^ 161 := by
    rw [mul_comm 9.1, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by norm_num) n.Qa.cast_nonneg
  have e : ((9 + 1) * (2⁻¹ ^ 290 + 2⁻¹ ^ 300) : ℝ) ≤ 2⁻¹ ^ 215 := by norm_num
  rw [small]; linarith

theorem loop_mem (h : n.L = 2 ^ 24 - 2) (hm : m ≤ 9) :
    1 ≤ loopFactor (n.figures m) n.L ∧ loopFactor (n.figures m) n.L ≤ exp (11 * (1 / 2 ^ 108) + 1.01 / 2 ^ 90) := by
  have hL : (n.L : ℝ) = 16777214 := by rw [h]; norm_num
  have m7 : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  have e : exp (-n.L / (2 ^ 18 + 2 ^ 8)) ≤ 1 / 2 ^ 90 := by
    have a : exp (-n.L / (2 ^ 18 + 2 ^ 8)) ≤ 1 / exp ((90 : ℕ) * log 2) := by
      rw [one_div, ← exp_neg]; exact exp_le_exp.2 (by rw [hL]; push_cast; linarith [log_two_lt_d9])
    rwa [exp_nat_mul, exp_log two_pos] at a
  have p : 0 < 1 - exp (-n.L / (2 ^ 18 + 2 ^ 8)) := by linarith [show (1 : ℝ) / 2 ^ 90 < 1 by norm_num]
  have s : loopFactor (n.figures m) n.L = es ^ (m + 2) / (1 - exp (-n.L / (2 ^ 18 + 2 ^ 8))) := rfl
  rw [s]
  constructor
  · rw [le_div_iff₀ p]; linarith [one_le_pow₀ (n := m + 2) es_mem.1, exp_pos (-n.L / (2 ^ 18 + 2 ^ 8) : ℝ)]
  · rw [exp_add, div_eq_mul_inv]
    refine mul_le_mul ((es_pow _).trans (exp_le_exp.2 (by push_cast; gcongr; linarith))) ?_ (inv_pos.2 p).le (exp_pos _).le
    refine le_trans ?_ (add_one_le_exp _)
    exact (inv_anti₀ (by norm_num) (sub_le_sub_left e 1)).trans (by norm_num)

/-- All factors of the bound. -/
theorem factors_le (h : n.AtCaps) (hm : m ≤ 9) :
    (n.Z * es ^ m) ^ n.Qa * exp (n.Qs * price n.α m) * loopFactor (n.figures m) n.L ^ n.Qa ≤ exp 0.338 := by
  obtain ⟨⟨hZ, -⟩, ⟨hα, hL, -⟩, ha, hs, -⟩ := h
  replace ha : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  replace hs : (n.Qs : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hs
  have m7 : (m : ℝ) ≤ 9 := by exact_mod_cast hm
  have e0 := zero_le_one.trans es_mem.1
  have z : n.Z * es ^ m ≤ exp (0.305 / 2 ^ 72 + 9 * (1 / 2 ^ 108)) := by
    rw [exp_add, hZ]
    exact mul_le_mul (by linarith [add_one_le_exp (0.305 / 2 ^ 72 : ℝ)]) ((es_pow m).trans (by gcongr)) (by positivity) (exp_pos _).le
  have z := pow_le_pow_left₀ (by rw [hZ]; positivity) z n.Qa
  have l := pow_le_pow_left₀ (zero_le_one.trans (loop_mem hL hm).1) (loop_mem hL hm).2 n.Qa
  have r : ((2 : ℝ) ^ (-40.5 : ℝ)) ^ 2 = 1 / 2 ^ 81 := by
    have := Proof.bits_pow 40.5 2
    rwa [show (40.5 : ℝ) * (2 : ℕ) = 81 by norm_num, Proof.bits_lit] at this
  have p : n.Qs * price n.α m ≤ 2 ^ 64 * (0.51 * 5975 * (1 / 2 ^ 81) + 8 * 9 * (2 : ℝ)⁻¹ ^ 77) := by
    rw [price, hα, r]; gcongr
  rw [← exp_nat_mul] at z l
  refine (mul_le_mul (mul_le_mul z (exp_le_exp.2 p) (exp_pos _).le (exp_pos _).le) l
    (pow_nonneg (zero_le_one.trans (loop_mem hL hm).1) _) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.2 (le_trans (b := 2 ^ 72 * (0.305 / 2 ^ 72 + 9 * (1 / 2 ^ 108)) +
    2 ^ 64 * (0.51 * 5975 * (1 / 2 ^ 81) + 8 * 9 * (2 : ℝ)⁻¹ ^ 77) + 2 ^ 72 * (11 * (1 / 2 ^ 108) + 1.01 / 2 ^ 90)) (by gcongr) (by norm_num))

/-- **The bound at the caps.** -/
theorem reading : Reading := fun n h m hm x₀ hx₀ => by
  rw [bound]
  have hs := h.order.2.2.2
  have hx : 0 ≤ x₀ + n.Qa * n.spill := by positivity
  generalize x₀ + n.Qa * n.spill = x at hx ⊢
  have s := small_le h hm
  have f := factors_le h hm
  obtain ⟨⟨hZ, -⟩, ⟨hα, hL, hR, -⟩, ha, -⟩ := h
  replace ha : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast ha
  have hL' : (n.L : ℝ) = 16777214 := by rw [hL]; norm_num
  have e0 := zero_le_one.trans es_mem.1
  have l := one_le_pow₀ (n := n.Qa) (loop_mem hL hm).1
  set F := loopFactor (n.figures m) n.L ^ n.Qa
  set y := max (2⁻¹ ^ 192) (x + (n.calls + 2 ^ 114 : ℝ) ^ 2 / 2 ^ 513)
  have y0 : 0 < y := lt_max_of_lt_left (by positivity)
  have a : x + (n.calls + 2 ^ 12 * (n.L + 2) * n.moves + 4 : ℝ) ^ 2 / 2 ^ 513 ≤ y := by
    refine le_max_of_le_right ?_
    have : (2 ^ 12 * (n.L + 2) * n.moves + 4 : ℝ) ≤ 2 ^ 114 := by
      rw [moves, hL']; push_cast
      exact le_trans (b := 2 ^ 12 * (16777214 + 2) * (32 * 2 ^ 72 + 1) + 4) (by gcongr) (by norm_num)
    rw [add_assoc (n.calls : ℝ)]
    exact add_le_add_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg n.calls.cast_nonneg (add_nonneg
      (mul_nonneg (by positivity) n.moves.cast_nonneg) (by norm_num))) (add_le_add_right this _) 2) (pow_nonneg zero_le_two _)) _
  have b : (F * n.R * (x + (n.calls + 2 ^ 12 * (n.L + 2) * n.moves + 4 : ℝ) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α) ≤
      F * n.R * y ^ (1 - 1 / 5975 : ℝ) := by
    have k : 1 ≤ F * n.R := one_le_mul_of_one_le_of_one_le l hR
    rw [hα]
    refine (rpow_le_rpow (mul_nonneg (by positivity) (add_nonneg hx (div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _))))
      (mul_le_mul_of_nonneg_left a (by positivity)) (by norm_num)).trans ?_
    rw [mul_rpow (by positivity) y0.le]
    exact mul_le_mul_of_nonneg_right (rpow_le_self_of_one_le k (by norm_num)) (by positivity)
  have c := Proof.power_loss (x := y) (a := 1 / 5975) (L := 0.338) (b := 0.52)
    (by rw [Proof.bits_lit, one_div, ← inv_pow]; exact le_max_left ..) (by norm_num) (by linarith [log_two_gt_d9])
  refine add_le_add s ((mul_le_mul_of_nonneg_left b (by rw [hZ]; positivity)).trans ?_)
  rw [mul_assoc F, ← mul_assoc, mul_right_comm _ n.R y, mul_comm n.R, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right f (by positivity)).trans c) (by positivity)

end Glaze.Game.Joined.Qty
