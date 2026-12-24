import RimeCapped.Proof.Any.Rows.Rest
import RimeCapped.Proof.Rows.Figures
/-! # The terms of the theorem at the nineteen rows -/
set_option exponentiation.threshold 600
namespace RimeCapped.Any.Rows
open Real Common Row RimeCapped.Num
open RimeCapped.Rows (two_rpow zero_le_offers topRate_nonneg e1_near)

/-- The exponent as a rational number. -/
def powerQ (r : Ints) : ℚ := (1 - 1 / (r.picked.a * (1 - 1 / r.picked.R))) * (1 - 1 / 2 ^ 14)
theorem power_eq (r : Ints) : r.power = powerQ r := by unfold Ints.power powerQ; push_cast; rfl
theorem shown_ok : ∀ r ∈ rows, ((r.shape.N - r.T + 1) * r.Qa ≤ 2 ^ 47 ∧ r.T ≤ 7 ∧ r.m ≤ 40 ∧ 0 < r.lm ∧ side r ≤ 1 / 2 ^ 12) ∧
    (1 / 10 ≤ r.shown.factor ∧ r.shown.factor ≤ 2 ∧ 0 ≤ r.shown.flip ∧ r.shown.flip ≤ 4 ∧ 0 < r.shown.pass) ∧
    (expUp (-(r.lm / 2 ^ 16)) < 1 ∧ 1 / (1 - expUp (-(r.lm / 2 ^ 16))) ≤ expDown (r.shown.flip * lnTwoDown)) ∧
    (r.shown.factor + 204 * (1 - powerQ r) - r.shown.lost ≤ 0 ∧
      expUp ((r.shown.factor + 204 * (1 - powerQ r) - r.shown.lost) * lnTwoDown) ≤ r.shown.pass) ∧
    99 / 100 ≤ 1 - 1 / (r.picked.a * (1 - 1 / r.picked.R) : ℚ) ∧ 0 ≤ 1 / (r.picked.a * (1 - 1 / r.picked.R) : ℚ) := by decide +kernel

theorem exp_small {x : ℝ} (h : x ≤ 1 / 2 ^ 12) : exp x ≤ 1.001 := by
  have := (abs_le.1 (abs_exp_sub_one_le (x := 1 / 2 ^ 12) (by rw [abs_of_nonneg] <;> norm_num))).2
  rw [abs_of_nonneg (by norm_num)] at this
  exact (exp_le_exp.2 h).trans (by norm_num at this ⊢; linarith)
/-- The exponent 1 - 2^-14 costs little near 2^-130. -/
theorem near_power {x c : ℝ} (x0 : 0 ≤ x) (c1 : 1 ≤ c) (h : x ≤ c / 2 ^ 130) : x ^ (1 - 1 / 2 ^ 14 : ℝ) ≤ 1.012 * (c / 2 ^ 130) := by
  have p : 0 < c / 2 ^ 130 := by positivity
  refine (rpow_le_rpow x0 h (by norm_num)).trans ?_
  have l : -91 ≤ log (c / 2 ^ 130) := by
    have a : log (1 / 2 ^ 130 : ℝ) ≤ log (c / 2 ^ 130) := log_le_log (by norm_num) (div_le_div_of_nonneg_right c1 (by norm_num))
    rw [one_div, log_inv, log_pow] at a
    have := log_two_lt_d9; push_cast at a; linarith
  have e : exp (91 / 2 ^ 14 : ℝ) ≤ 1.012 := by
    have := (abs_le.1 (abs_exp_sub_one_le (x := 91 / 2 ^ 14) (by rw [abs_of_nonneg] <;> norm_num))).2
    rw [abs_of_nonneg (by norm_num)] at this; norm_num at this ⊢; linarith
  rw [rpow_def_of_pos p, mul_sub, mul_one, sub_eq_add_neg, exp_add, exp_log p, mul_comm]
  exact mul_le_mul_of_nonneg_right ((exp_le_exp.2 (by linarith)).trans e) p.le

variable {r : Ints} (hr : r ∈ rows) (t : Tests r) (C : {U : Finset (Fin r.shape.N) // U.card = r.T - 1}) {n f : ℝ}
include hr
theorem attempts_le : (holders (r.sharing t C) : ℝ) * r.Qa ≤ 2 ^ 47 := by exact_mod_cast (shown_ok r hr).1.1
theorem good_le : goodTerm (r.choice n f) (r.sharing t C) ≤ 42 / 2 ^ 130 := by
  have k := (Nat.cast_le (α := ℝ)).2 (card_small hr t C)
  push_cast at k
  have e := exp_small ((mul_le_mul_of_nonneg_right k (show (0 : ℝ) ≤ 2816 / 2 ^ 80 by norm_num)).trans (by norm_num))
  have p := near_power (x := (((40 : ℕ) : ℝ) + 1) / 2 ^ 130) (c := 41) (by norm_num) (by norm_num) (by norm_num)
  exact (mul_le_mul e p (rpow_nonneg (by norm_num) _) (by norm_num)).trans (by norm_num)
theorem over_le (ho : Offers) (ht : Top) : 0 ≤ overTerm r.shape.ℓ (r.sharing t C) ∧ overTerm r.shape.ℓ (r.sharing t C) ≤ 1 / 2 ^ 126 := by
  have a := ho r hr t; have c := zero_le_offers (r.row t); have d := topRate_nonneg (r.row t)
  have e : (0 : ℝ) ≤ r.Qa := Nat.cast_nonneg _
  have k : 0 ≤ RimeCapped.overTerm (r.row t) ∧ RimeCapped.overTerm (r.row t) ≤ 8 * r.Qa * topRate (r.row t) := by
    unfold RimeCapped.overTerm
    exact ⟨by positivity, by nlinarith [mul_le_mul_of_nonneg_left a (mul_nonneg e d)]⟩
  exact ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_pos two_pos _).le k.1),
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k.2 (pow_pos two_pos _).le) (Nat.cast_nonneg _)).trans (ht r hr t)⟩
omit hr in
theorem draw_le (h : n + f ≤ 1 / 2 ^ 59) : drawLoss (r.choice n f) (r.sharing t C) ≤ side r - 1 / 2 ^ 98 := by
  have e : (0 : ℝ) ≤ ((r.shape.N - r.T + 1 : ℕ) : ℝ) * r.Qa := by positivity
  show (2 : ℝ) ^ (r.shape.N - r.T + 1) * (2816 / 2 ^ 80) + ((r.shape.N - r.T + 1 : ℕ) : ℝ) * r.Qa * (n + f) ≤ _
  unfold side
  generalize r.shape.N - r.T + 1 = g at *
  push_cast
  linarith [mul_le_mul_of_nonneg_left h e]
theorem side_le : (side r : ℝ) ≤ 1 / 2 ^ 12 := by
  have := (Rat.cast_le (K := ℝ)).2 (shown_ok r hr).1.2.2.2.2; push_cast at this; exact this
theorem end_le : endLoss (r.choice n f) (r.sharing t C) ≤ 1 / 2 ^ 98 := by
  have a := attempts_le hr t C; have b := e1_near r.toInts n f
  show (2 ^ 25 : ℝ) * holders (r.sharing t C) * r.Qa * ((r.toInts.choice n f).e1 - 1) + 2816 / 2 ^ 110 ≤ _
  nlinarith [mul_le_mul a b.2 (by linarith) (by norm_num)]
theorem flip_le : 1 ≤ flip (r.row t) .released ∧ flip (r.row t) .released ≤ 2 ^ (r.shown.flip : ℝ) := by
  obtain ⟨⟨-, -, -, l0, -⟩, ⟨-, -, f0, f4, -⟩, ⟨k1, k2⟩, -⟩ := shown_ok r hr
  have l0' : (0 : ℝ) < r.lm / 2 ^ 16 := div_pos (by exact_mod_cast l0) (by norm_num)
  have z1 : (0 : ℚ) ≤ r.lm / 2 ^ 16 := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have z2 : 0 ≤ r.shown.flip * lnTwoDown := mul_nonneg f0 (by norm_num [lnTwoDown])
  have u := exp_le_expUp (x := -(r.lm / 2 ^ 16)) (by linarith)
  have d := expDown_le (x := r.shown.flip * lnTwoDown) (by linarith)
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
theorem lost_le : 2 ^ (r.shown.factor : ℝ) * (1 / 2 ^ 204) ^ r.power / r.shown.pass ≤ (2 : ℝ) ^ (r.shown.lost - 204 : ℝ) := by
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
  intro r hr t C n f h
  have a := draw_le t C h; have b := end_le (n := n) (f := f) hr t C
  refine ⟨(hn r n f).2, ?_, ?_, b, ?_, (flip_le hr t).2, lost_le hr⟩
  · exact (add_le_add (good_le hr t C) (over_le hr t C ho ht).2).trans (by norm_num)
  · exact a.trans ((sub_le_self _ (by norm_num)).trans (side_le hr))
  · rw [two_rpow, exp_le_exp]; linarith [hk r hr t C n f]
end RimeCapped.Any.Rows
