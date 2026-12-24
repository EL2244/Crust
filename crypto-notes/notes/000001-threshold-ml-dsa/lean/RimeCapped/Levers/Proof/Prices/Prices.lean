import RimeCapped.Levers.Proof.Prices.Narrowing
import RimeCapped.Levers.Proof.Prices.Mixture
import RimeCapped.Proof.Prices.Run
/-! # The price of a flag and of a release -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Real Common Levers.Row
open Rime.Lemmas.GaussianHints (split_rate split_e1_le)
open scoped ENNReal
variable {ρ : Row} {κ : Choice} {A : Mat}

/-- The density of covariance Σ(I) at y + u, on the coset of w. -/
def weight (A : Mat) (I : ρ.Places) (w : Vec 6 Fq) (u : Centre) (y : Pair) : ℝ :=
  if image A y = w then density I (cast y + u) else 0
section
variable (I : ρ.Places) (w : Vec 6 Fq) (u : Centre)
theorem weight_nonneg (y : Pair) : 0 ≤ weight A I w u y := by unfold weight; split_ifs; exacts [density_nonneg _, le_rfl]
theorem weight_eq (y : Pair) : weight A I w u y = if image A y = w then bell (lowered 0 I) (cast y - -u) else 0 := by
  rw [weight, density_eq_bell, sub_neg_eq_add]
theorem tsum_weight : ∑' y, weight A I w u y = cosetReal A (lowered 0 I) (-u) w := tsum_congr (weight_eq I w u)
theorem Fit.summable_weight (F : Fit ρ κ) : Summable (weight A I w u) :=
  (((F.above_zero I).positive F).summable_ite (-u) _).congr fun y => (weight_eq I w u y).symm
theorem onCoset_weight (F : Fit ρ κ) (G : Good ρ κ A) (y : Pair) :
    onCoset 0 A (-u) I w y = .ofReal (weight A I w u y / ∑' y, weight A I w u y) := by
  rw [onCoset_apply F G le_rfl F.shares.2.2.1, tsum_weight, weight_eq, ite_div, apply_ite ENNReal.ofReal, zero_div,
    ENNReal.ofReal_zero]
theorem tsum_weight_pos (F : Fit ρ κ) (G : Good ρ κ A) : 0 < ∑' y, weight A I w u y :=
  (cosetReal_pos F G (F.above_zero I) _ w).trans_eq (tsum_weight I w u).symm
theorem tsum_weight_le (F : Fit ρ κ) (G : Good ρ κ A) (u' : Centre) : ∑' y, weight A I w u y ≤ κ.e1 * ∑' y, weight A I w u' y := by
  rw [tsum_weight, tsum_weight]; exact cosetReal_ratio F G (F.above_zero I) (F.above_zero I) _ _ w w
theorem tsum_mul_weight_le (F : Fit ρ κ) (G : Good ρ κ A) (u' : Centre) {k : ℝ} (hk : 0 ≤ k) :
    ∑' y, ENNReal.ofReal (k * weight A I w u y) ≤ .ofReal (κ.en * k * ∑' y, weight A I w u' y) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg hk (weight_nonneg I w u y)) ((F.summable_weight I w u).mul_left k),
    tsum_mul_left, mul_comm κ.en, mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((tsum_weight_le I w u F G u').trans
    (mul_le_mul_of_nonneg_right F.e1_le_en (tsum_weight_pos I w u' F G).le)) hk)
variable (c : Challenge) (x : Centre)
theorem Fit.nu_sq (F : Fit ρ κ) : nu I c x ^ 2 = Row.inner I (ρ.shift c x) (ρ.shift c x) := sq_sqrt (F.inner_nonneg _)
/-- The ideal weight times e^-θ is M times the weight of the nonce. -/
theorem weight_mul_exp (F : Fit ρ κ) (y : Pair) :
    weight A I w (ρ.shift c x) y * exp (-theta I c x y) = ρ.M * weight A I w 0 y := by
  unfold weight
  split_ifs
  · rw [density_add, add_zero, theta, ← F.nu_sq, mul_assoc, ← exp_add, neg_sub, add_sub_cancel,
      exp_log (zero_lt_one.trans F.orders.1), mul_comm]
  · rw [zero_mul, mul_zero]
theorem weight_mul_exp_sq (F : Fit ρ κ) (y : Pair) : weight A I w (ρ.shift c x) y * exp (-theta I c x y) ^ 2 =
    ρ.M ^ 2 * exp (nu I c x ^ 2) * weight A I w (-ρ.shift c x) y := by
  rw [sq, ← mul_assoc, weight_mul_exp I w c x F]
  unfold weight
  split_ifs
  · have e (s t l : ℝ) : -(-s - t / 2 - l) = l + t + (- -s - - -t / 2) := by ring
    rw [add_zero, density_add, theta, inner_neg, inner_comm I _ (-_), inner_comm I _ (-_), inner_neg, inner_neg,
      inner_comm I _ (cast y), ← F.nu_sq, e, exp_add, exp_add, exp_log (zero_lt_one.trans F.orders.1)]
    generalize density I (cast y) = D, exp (nu I c x ^ 2) = E, exp (_ - _) = E'
    ring
  · rw [mul_zero, zero_mul, mul_zero]
theorem ramp_weight_le (F : Fit ρ κ) (G : Good ρ κ A) {H : ℝ → ℝ} (h : Ramp H) :
    ∑' y, ENNReal.ofReal (weight A I w (ρ.shift c x) y * H (theta I c x y)) ≤
      .ofReal (κ.en * κ.meanOf ρ.M H (nu I c x) * ∑' y, weight A I w (ρ.shift c x) y) := by
  refine (ramp_sum_le narrowing F G h I c x w).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_right_comm, tsum_weight]
  refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (le_cosetReal F G (F.above_zero I) _ w) (zero_le_one.trans F.one_le_en))) (h.meanOf_nonneg _ _ _)
  rw [Choice.en, div_mul_div_comm, mul_comm (1 + κ.narrow), mul_div_mul_left _ _ (sub_pos.2 F.eps_lt_one).ne']
end

theorem prices : Prices := by
  refine fun ρ κ F => ⟨F.costs, fun A G accept acc I c x w => ?_⟩
  intro ν run hν
  obtain ⟨hM, ha, -, -, -, hd, -⟩ := F.orders
  have M0 : 0 < ρ.M := zero_lt_one.trans hM
  have a0 : 0 ≤ κ.a := zero_le_two.trans ha
  have en0 : 0 ≤ κ.en := zero_le_one.trans F.one_le_en
  have ν0 : 0 ≤ ν := sqrt_nonneg _
  let r : Pair → ℝ := fun y => (accept (theta I c x y) true).toReal
  have pt (y : Pair) := point_bounds ha hd (r := r y) ENNReal.toReal_nonneg (acc _).1 (acc _).2.1 (acc _).2.2
  have u0 (y : Pair) : 0 ≤ r y * exp (-theta I c x y) := mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le
  have Zf := tsum_weight_pos I w (ρ.shift c x) F G
  have Zr := tsum_weight_pos I w 0 F G
  obtain ⟨lo, hi, R⟩ := release_price (P := Prod.fst <$> given run (·.2)) (P' := onCoset 0 A (-ρ.shift c x) I w)
    (weight A I w (ρ.shift c x)) (fun y => r y * exp (-theta I c x y)) (fun y => max (theta I c x y) 0)
    (fun y => clipped κ.a (theta I c x y)) (fun y => exp (-theta I c x y)) (δ := κ.clip ρ.M ν) (weight_nonneg I w _) u0
    (fun y => (pt y).1) (fun _ => le_max_right _ _) (fun _ => (ramp_clipped a0).nonneg _) (fun _ => (exp_pos _).le) hd ha
    (mul_nonneg en0 (ramp_max.meanOf_nonneg κ ρ.M ν)) (mul_nonneg en0 M0.le)
    (mul_nonneg en0 ((ramp_clipped a0).meanOf_nonneg κ ρ.M ν)) (A4 := κ.en * (ρ.M ^ 2 * exp (ν ^ 2))) (by positivity)
    (fun y => (pt y).2.1) (fun y => (pt y).2.2) (F.summable_weight I w _) Zf (ramp_weight_le I w c x F G ramp_max)
    (by simp only [weight_mul_exp I w c x F]; exact tsum_mul_weight_le I w 0 F G _ M0.le)
    (ramp_weight_le I w c x F G (ramp_clipped a0))
    (by simp only [weight_mul_exp_sq I w c x F]; exact tsum_mul_weight_le I w _ F G _ (by positivity))
    (by rw [clip_eq]; ring) (F.clip_le ν0 hν)
  have δ2 := F.clip_le ν0 hν
  have su : Summable fun y => weight A I w (ρ.shift c x) y * (r y * exp (-theta I c x y)) :=
    (F.summable_weight I w _).of_nonneg_of_le (fun y => mul_nonneg (weight_nonneg I w _ y) (u0 y))
      fun y => mul_le_of_le_one_right (weight_nonneg I w _ y) (pt y).1
  have K0 := mul_pos M0 Zr
  have mass (y : Pair) : onCoset 0 A 0 I w y * accept (theta I c x y) true = .ofReal
      (weight A I w (ρ.shift c x) y * (r y * exp (-theta I c x y)) / (ρ.M * ∑' y, weight A I w 0 y)) := by
    have := onCoset_weight I w 0 F G y
    rw [neg_zero] at this
    rw [this, mul_left_comm, weight_mul_exp I w c x F, mul_div_assoc, mul_div_mul_left _ _ M0.ne', ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.apply_ne_top _ _), mul_comm]
  have total : ∑' y, onCoset 0 A 0 I w y * accept (theta I c x y) true = .ofReal
      ((∑' y, weight A I w (ρ.shift c x) y * (r y * exp (-theta I c x y))) / (ρ.M * ∑' y, weight A I w 0 y)) := by
    rw [tsum_congr mass, ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg
      (fun y => div_nonneg (mul_nonneg (weight_nonneg I w _ y) (u0 y)) K0.le) (su.div_const _)]
  have U0 := (mul_pos (by linarith : 0 < 1 - κ.clip ρ.M ν) Zf).trans_le lo
  obtain ⟨e0, e1⟩ := F.smoothing.2.1
  refine ⟨flag_price ((run_flag _ _).trans total) (div_pos U0 K0).le hM ha ?_, ?_⟩
  · rw [← mul_div_assoc, mul_div_mul_left _ _ M0.ne']
    refine (split_rate Zr e0 F.one_le_e1 (split_e1_le e0 (e1.trans (by norm_num)))
      (Rime.Lemmas.Renyi.Resp.one_sub_inv_e1_le e0 F.eps_lt_one) (F.clip_nonneg ν) δ2 lo hi (tsum_weight_le I w _ F G 0)
      (tsum_weight_le I w 0 F G _)).2.2.trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right F.e1_le_en (F.clip_nonneg ν))
  · refine (R (fun y => ?_) (onCoset_weight I w _ F G)).trans_eq ?_
    · refine (run_given _ _ (total.trans_ne (ENNReal.ofReal_pos.2 (div_pos U0 K0)).ne') y).trans ?_
      rw [total, mass, ← ENNReal.ofReal_div_of_pos (div_pos U0 K0), div_div_div_cancel_right₀ K0.ne']
    · rw [releaseCost_eq]
      refine congrArg (fun t => ENNReal.ofReal (exp (min t _))) ?_
      generalize κ.meanOf ρ.M (clipped κ.a) ν = m, exp (2 * κ.a * κ.clip ρ.M ν) = E, exp (ν ^ 2) = E'
      field_simp
end RimeCapped.Levers
