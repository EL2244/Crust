import RimeCapped.Proof.Rows.Fit
/-! # The terms of the theorem at the rows -/
set_option exponentiation.threshold 600
namespace RimeCapped.Rows
open Real Common Row Num

/-- The exponent as a rational number. -/
def powerQ (r : Ints) : ℚ := (1 - 1 / (r.picked.a * (1 - 1 / r.picked.R))) * (1 - 1 / 2 ^ 14)
theorem power_eq (r : Ints) : r.power = powerQ r := by unfold Ints.power powerQ; push_cast; rfl
theorem shown_ok : ∀ r ∈ rows, (r.Qa ≤ 2 ^ 35 * 53 / 100 ∧ r.T ≤ 17 ∧ r.m ≤ 40 ∧ 0 < r.lm ∧ r.lm < 2 ^ 16) ∧
    (1 / 10 ≤ r.shown.factor ∧ r.shown.factor ≤ 2 ∧ 0 ≤ r.shown.flip ∧ r.shown.flip ≤ 4 ∧ 0 < r.shown.pass) ∧
    (expUp (-(r.lm / 2 ^ 16)) < 1 ∧ 1 / (1 - expUp (-(r.lm / 2 ^ 16))) ≤ expDown (r.shown.flip * lnTwoDown)) ∧
    (r.shown.factor + 204 * (1 - powerQ r) - r.shown.lost ≤ 0 ∧
      expUp ((r.shown.factor + 204 * (1 - powerQ r) - r.shown.lost) * lnTwoDown) ≤ r.shown.pass) ∧
    99 / 100 ≤ 1 - 1 / (r.picked.a * (1 - 1 / r.picked.R) : ℚ) ∧ 0 ≤ 1 / (r.picked.a * (1 - 1 / r.picked.R) : ℚ) := by decide +kernel

theorem e1_near (r : Ints) (n f : ℝ) : 1 ≤ (r.choice n f).e1 ∧ (r.choice n f).e1 - 1 ≤ 1 / 2 ^ 300 := by
  have h : (r.choice n f).ε ≤ 1 / 2 ^ 302 := half_pow_le (by norm_num)
  have h0 : 0 ≤ (r.choice n f).ε := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  unfold Choice.e1
  generalize (r.choice n f).ε = x at *
  have p : 0 < 1 - x := by norm_num at h; linarith
  refine ⟨by rw [one_le_div p]; linarith, ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ p]
  norm_num at h ⊢
  nlinarith

theorem two_rpow (x : ℝ) : (2 : ℝ) ^ x = exp (x * log 2) := by rw [rpow_def_of_pos two_pos, mul_comm]
theorem zero_le_offers (ρ : Row) : 0 ≤ offers ρ := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
theorem topRate_nonneg (ρ : Row) : 0 ≤ topRate ρ := by unfold topRate meanRate; positivity

variable {r : Ints} (hr : r ∈ rows) (t : Tests r) {n f : ℝ}
include hr
theorem qa_le : (r.Qa : ℝ) ≤ 2 ^ 35 * 53 / 100 :=
  (Nat.cast_le.2 (shown_ok r hr).1.1).trans (by norm_num)
theorem key_le (ho : Offers) (ht : Top) : 0 ≤ overTerm (r.row t) ∧ overTerm (r.row t) ≤ 1 / 2 ^ 126 := by
  have a := ho r hr t; have b := ht r hr t; have c := zero_le_offers (r.row t); have d := topRate_nonneg (r.row t)
  have e : (0 : ℝ) ≤ r.Qa := Nat.cast_nonneg _
  unfold overTerm
  exact ⟨by positivity, le_trans (by nlinarith [mul_le_mul_of_nonneg_left a (mul_nonneg e d)]) b⟩
theorem draw_le (h : n + f ≤ 1 / 2 ^ 59) : drawLoss (r.choice n f) (r.row t) ≤ 1 / 2 ^ 24 := by
  have a := qa_le hr; have e : (0 : ℝ) ≤ r.Qa := Nat.cast_nonneg _
  show (2816 / 2 ^ 80 : ℝ) + r.Qa * (n + f) ≤ _
  nlinarith [mul_le_mul_of_nonneg_left h e]
theorem end_le : endLoss (r.choice n f) (r.row t) ≤ 1 / 2 ^ 98 := by
  have a := qa_le hr; have e : (0 : ℝ) ≤ r.Qa := Nat.cast_nonneg _; have b := e1_near r n f
  show (2 ^ 25 : ℝ) * r.Qa * ((r.choice n f).e1 - 1) + 2816 / 2 ^ 110 ≤ _
  nlinarith [mul_le_mul a b.2 (by linarith) (by norm_num)]
theorem flip_le : 1 ≤ flip (r.row t) .released ∧ flip (r.row t) .released ≤ 2 ^ (r.shown.flip : ℝ) := by
  obtain ⟨⟨-, -, -, l0, -⟩, ⟨-, -, f0, f4, -⟩, ⟨k1, k2⟩, -⟩ := shown_ok r hr
  have l0' : (0 : ℝ) < r.lm / 2 ^ 16 := div_pos (by exact_mod_cast l0) (by norm_num)
  have u := exp_le_expUp (x := -(r.lm / 2 ^ 16)) (by have : (0 : ℚ) ≤ r.lm / 2 ^ 16 := by positivity
                                                     linarith)
  have d := expDown_le (x := r.shown.flip * lnTwoDown) (by have : 0 ≤ r.shown.flip * lnTwoDown := mul_nonneg f0 (by norm_num [lnTwoDown])
                                                           linarith)
  have k1' := (Rat.cast_lt (K := ℝ)).2 k1; have k2' := (Rat.cast_le (K := ℝ)).2 k2
  push_cast at u d k1' k2'
  have M1 := one_lt_exp_iff.2 l0'
  have e : flip (r.row t) .released = 1 / (1 - exp (-(r.lm / 2 ^ 16))) := by
    show exp (r.lm / 2 ^ 16) / (exp (r.lm / 2 ^ 16) - 1) = _
    have : exp ((r.lm : ℝ) / 2 ^ 16) - 1 ≠ 0 := by linarith
    rw [exp_neg]; field_simp
  rw [e, two_rpow]
  refine ⟨by rw [one_le_div (by linarith)]; linarith [exp_pos (-((r.lm : ℝ) / 2 ^ 16))], ?_⟩
  refine (one_div_le_one_div_of_le (by linarith) (by linarith)).trans (k2'.trans (d.trans (exp_le_exp.2 ?_)))
  exact mul_le_mul_of_nonneg_left lnTwoDown_le (by exact_mod_cast f0)
theorem level_le : 2 ^ (r.shown.factor : ℝ) * (1 / 2 ^ 204) ^ r.power / r.shown.pass ≤ (2 : ℝ) ^ (r.shown.lost - 204 : ℝ) := by
  obtain ⟨-, ⟨-, -, -, -, p0⟩, -, ⟨k1, k2⟩, -⟩ := shown_ok r hr
  have u := exp_le_expUp (x := (r.shown.factor + 204 * (1 - powerQ r) - r.shown.lost) * lnTwoDown)
    ((mul_nonpos_of_nonpos_of_nonneg k1 (by norm_num [lnTwoDown])).trans_lt (by norm_num))
  have k1' := (Rat.cast_le (K := ℝ)).2 k1; have k2' := (Rat.cast_le (K := ℝ)).2 k2
  push_cast at u k1'
  have e : (1 / 2 ^ 204 : ℝ) = 2 ^ (-204 : ℝ) := by rw [rpow_neg zero_le_two, one_div]; norm_num
  rw [div_le_iff₀ (by exact_mod_cast p0), e, ← rpow_mul zero_le_two, power_eq, two_rpow, two_rpow, two_rpow, ← exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (u.trans k2') (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  nlinarith [mul_le_mul_of_nonpos_left lnTwoDown_le k1']
omit hr

theorem losses_of (ho : Offers) (ht : Top) (hn : Narrow) (hk : Costs) : Losses := by
  intro r hr t n f h
  refine ⟨(hn r n f).2, ?_, draw_le hr t h, end_le hr t, ?_, (flip_le hr t).2, level_le hr⟩
  · have := (key_le hr t ho ht).2
    show (((40 : ℕ) : ℝ) + 1) / 2 ^ 130 + _ ≤ _
    norm_num at this ⊢; linarith
  · have a := draw_le hr t h; have b := end_le (n := n) (f := f) hr t; have c := (hk r hr t n f).2
    rw [two_rpow, exp_le_exp]
    norm_num at a b c ⊢; linarith
end RimeCapped.Rows
