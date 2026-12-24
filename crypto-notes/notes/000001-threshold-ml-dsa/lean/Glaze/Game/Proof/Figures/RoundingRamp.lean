import Glaze.Game.Proof.Figures.RoundingEuler
import Mathlib.Analysis.Fourier.AddCircle
/-! # A continuous periodic function above `exp (y e)`, where `e` is the error of rounding, and its Fourier series -/
noncomputable section
namespace Glaze.Game.Qty
open Real Filter MeasureTheory
open scoped Topology

/-- `g` lies above the exponential of the error, and its coefficients `c` are nearly those of that exponential. -/
structure Above (y S : ℝ) (g : ℝ → ℝ) (c : ℤ → ℂ) : Prop where
  cont : Continuous g
  summable : Summable fun m => ‖c m‖
  sum : ∀ s : ℝ, HasSum (fun m : ℤ => c m * Complex.exp (2 * π * Complex.I * m * s)) (g s)
  above : ∀ (s : ℝ) (k : ℤ), |s - k| ≤ 1 / 2 → exp (y * (s - k)) ≤ g s
  zero : ‖c 0‖ ≤ S
  other : ∀ m : ℤ, m ≠ 0 → ‖c m‖ ≤ S * |y| / (2 * π * |(m : ℝ)|)

theorem Above.neg {y S g c} (h : Above y S g c) : Above (-y) S (fun s => g (-s)) fun m => c (-m) where
  cont := h.cont.comp continuous_neg
  summable := (Equiv.neg ℤ).summable_iff.2 h.summable
  sum s := ((Equiv.neg ℤ).hasSum_iff.2 (h.sum (-s))).congr_fun fun m => by simp
  above s k hk := by
    have := h.above (-s) (-k) (by push_cast; rwa [neg_sub_neg, abs_sub_comm])
    push_cast at this
    rwa [show -y * (s - k) = y * (-s - -k) by ring]
  zero := by simpa using h.zero
  other m hm := by simpa using h.other (-m) (neg_ne_zero.2 hm)

theorem above_zero {S : ℝ} (hS : 1 ≤ S) : Above 0 S (fun _ => 1) fun m => if m = 0 then 1 else 0 where
  cont := continuous_const
  summable := summable_of_ne_finset_zero (s := {0}) fun m hm => by simp [show m ≠ 0 by simpa using hm]
  sum s := by
    simpa using hasSum_single (f := fun m : ℤ => (if m = 0 then 1 else 0 : ℂ) * Complex.exp (2 * π * Complex.I * m * s)) 0
      fun m hm => by simp [hm]
  above s k _ := by simp
  zero := by simpa using hS
  other m hm := by simp [hm]

theorem piece (α c : ℂ) (a b : ℝ) : c * ∫ s in a..b, Complex.exp (α + c * s) = Complex.exp (α + c * b) - Complex.exp (α + c * a) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => Complex.exp (α + c * s))
    (fun t _ => (((((hasDerivAt_id' (t : ℂ)).const_mul c).const_add α).cexp).congr_deriv (by ring)).comp_ofReal)
    (Continuous.intervalIntegrable (by fun_prop) _ _)

theorem piece_real (α c a b : ℝ) : c * ∫ s in a..b, exp (α + c * s) = exp (α + c * b) - exp (α + c * a) := by
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s : ℝ => exp (α + c * s))
    (fun t _ => ((((hasDerivAt_id' t).const_mul c).const_add α).exp).congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- The error, with its jump replaced by a ramp of width `d`. -/
def tent (d s : ℝ) : ℝ := max s (1 / 2 - (s + 1 / 2) * ((1 - d) / d))
/-- The coefficients of `exp (y tent)`. -/
def rampCoef (d y : ℝ) (m : ℤ) : ℂ := ∫ s in (-(1 / 2) : ℝ)..(1 / 2), Complex.exp (-(2 * π * Complex.I * m * s)) * exp (y * tent d s)

theorem rampCoef_bounds {d y : ℝ} (d0 : 0 < d) (d1 : d < 1) (y0 : 0 < y) (m : ℤ) :
    ‖rampCoef d y m‖ * ‖(y - 2 * π * Complex.I * m : ℂ)‖ ≤ y * (shc (y / 2) / (1 - d)) ∧
      ‖rampCoef d y m‖ * (2 * π * |(m : ℝ)|) ^ 2 ≤ y / d * (2 * exp (y / 2)) := by
  obtain ⟨z, hz⟩ : ∃ z, z = y * ((1 - d) / d) := ⟨_, rfl⟩
  have z0 : 0 < z := by rw [hz]; have : 0 < 1 - d := by linarith
                        positivity
  have zd : z * d = y * (1 - d) := by rw [hz]; field_simp
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = 2 * π * Complex.I * m := ⟨_, rfl⟩
  have wre : w.re = 0 := by simp [hw]
  have wim : |w.im| = 2 * π * |(m : ℝ)| := by simp [hw, abs_mul, abs_of_pos pi_pos]
  have one : Complex.exp (w / 2) = Complex.exp (-(w / 2)) := by
    rw [show w / 2 = -(w / 2) + m * (2 * π * Complex.I) by rw [hw]; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    congr 1; rw [hw]; ring
  have ct : Continuous (tent d) := by unfold tent; fun_prop
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ s in (-(1 / 2) : ℝ)..(d - 1 / 2), Complex.exp (((y - z) / 2 : ℝ) + -(z + w) * s) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = ∫ s in (d - 1 / 2 : ℝ)..(1 / 2), Complex.exp (0 + (y - w) * s) := ⟨_, rfl⟩
  have split : rampCoef d y m = R + P := by
    rw [rampCoef, ← intervalIntegral.integral_add_adjacent_intervals (b := d - 1 / 2) (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), hR, hP, ← hw]
    congr 1 <;> refine intervalIntegral.integral_congr fun s hs => ?_
    · rw [Set.uIcc_of_le (by linarith)] at hs
      have : y * tent d s = (y - z) / 2 + -z * s := by
        rw [tent, max_eq_right, hz]
        · ring
        · rw [← mul_div_assoc, le_sub_comm, div_le_iff₀ d0]; nlinarith [hs.2]
      simp only [this, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
    · rw [Set.uIcc_of_le (by linarith)] at hs
      have : tent d s = s := by
        rw [tent, max_eq_left]
        rw [← mul_div_assoc, sub_le_comm, le_div_iff₀ d0]; nlinarith [hs.1]
      simp only [this, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring
  have zd' : (z : ℂ) * d = y * (1 - d) := by exact_mod_cast zd
  have eR := piece ((y - z) / 2 : ℝ) (-(z + w)) (-(1 / 2)) (d - 1 / 2)
  have eP := piece 0 (y - w) (d - 1 / 2) (1 / 2)
  rw [← hR, show (((y - z) / 2 : ℝ) + -(z + w) * (d - 1 / 2 : ℝ) : ℂ) = (y - w) * (d - 1 / 2 : ℝ) by push_cast; linear_combination -zd',
    show (((y - z) / 2 : ℝ) + -(z + w) * (-(1 / 2) : ℝ) : ℂ) = (y / 2 : ℝ) + w / 2 by push_cast; ring, Complex.exp_add, one] at eR
  rw [← hP, zero_add, zero_add, show ((y - w) * (1 / 2 : ℝ) : ℂ) = (y / 2 : ℝ) + -(w / 2) by push_cast; ring, Complex.exp_add] at eP
  have main : ‖rampCoef d y m‖ * ‖y - w‖ = y / d * ‖R‖ := by
    have d' : (d : ℂ) ≠ 0 := by exact_mod_cast d0.ne'
    rw [← norm_mul, show rampCoef d y m * (y - w) = (y / d : ℝ) * R by
      rw [split]; push_cast; field_simp; linear_combination d * eP + d * eR + R * zd', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have low : exp (-(y / 2)) ≤ exp (y * (d - 1 / 2)) := exp_le_exp.2 (by nlinarith)
  have high : exp (y * (d - 1 / 2)) ≤ exp (y / 2) := exp_le_exp.2 (by nlinarith)
  rw [← hw]
  constructor
  · have n : ‖R‖ ≤ ∫ s in (-(1 / 2) : ℝ)..(d - 1 / 2), exp ((y - z) / 2 + -z * s) := by
      rw [hR]
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans_eq (intervalIntegral.integral_congr fun s _ => ?_)
      simp [Complex.norm_exp, wre]
    have e := piece_real ((y - z) / 2) (-z) (-(1 / 2)) (d - 1 / 2)
    rw [show (y - z) / 2 + -z * (d - 1 / 2) = y * (d - 1 / 2) by linarith, show (y - z) / 2 + -z * -(1 / 2) = y / 2 by ring] at e
    have : z * ‖R‖ ≤ exp (y / 2) - exp (-(y / 2)) := by nlinarith
    rw [main, shc, if_neg (by positivity), sinh_eq, ← mul_div_assoc, le_div_iff₀ (by linarith)]
    calc y / d * ‖R‖ * (1 - d) = z * ‖R‖ := by rw [hz]; ring
      _ ≤ _ := this.trans_eq (by field_simp)
  · have a : 2 * π * |(m : ℝ)| ≤ ‖y - w‖ := by simpa [wim] using Complex.abs_im_le_norm (y - w)
    have b : 2 * π * |(m : ℝ)| ≤ ‖-(z + w)‖ := by simpa [wim] using Complex.abs_im_le_norm (-(z + w))
    have c : ‖-(z + w)‖ * ‖R‖ ≤ 2 * exp (y / 2) := by
      rw [← norm_mul, eR]
      refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_exp]
      simp [wre]
      simpa [two_mul] using high
    calc _ ≤ ‖rampCoef d y m‖ * (‖y - w‖ * ‖-(z + w)‖) := by rw [sq]; gcongr
      _ = y / d * (‖-(z + w)‖ * ‖R‖) := by rw [← mul_assoc, main]; ring
      _ ≤ _ := by gcongr

theorem above_pos {d y : ℝ} (d0 : 0 < d) (d1 : d < 1) (y0 : 0 < y) : ∃ g c, Above y (shc (y / 2) / (1 - d)) g c := by
  have ct : Continuous (tent d) := by unfold tent; fun_prop
  have ends : tent d (-(1 / 2)) = tent d (-(1 / 2) + 1) := by
    have : 0 < (1 - d) / d := div_pos (by linarith) d0
    rw [tent, tent, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  let G : AddCircle (1 : ℝ) → ℝ := AddCircle.liftIco 1 (-(1 / 2)) fun s => exp (y * tent d s)
  have cG : Continuous G := AddCircle.liftIco_continuous (by simp only [ends]) (Continuous.continuousOn (by fun_prop))
  have val (s : ℝ) (hs : s ∈ Set.Icc (-(1 / 2) : ℝ) (-(1 / 2) + 1)) : G s = exp (y * tent d s) := by
    rcases hs.2.eq_or_lt with rfl | h
    · rw [AddCircle.coe_add_period, ← ends]; exact AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩
    · exact AddCircle.liftIco_coe_apply ⟨hs.1, h⟩
  let F : C(AddCircle (1 : ℝ), ℂ) := ⟨fun x => G x, by fun_prop⟩
  have co : fourierCoeff F = rampCoef d y := funext fun m => by
    rw [fourierCoeff_eq_intervalIntegral _ _ (-(1 / 2)), rampCoef, div_one, one_smul, show (1 / 2 : ℝ) = -(1 / 2) + 1 by norm_num]
    norm_num
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le (by norm_num)] at hs
    simp [F, val s ⟨hs.1, by linarith [hs.2]⟩, ← Complex.exp_conj, map_ofNat]
  have sm : Summable fun m => ‖rampCoef d y m‖ := by
    refine .of_norm_bounded_eventually ((summable_one_div_int_pow.2 one_lt_two).mul_left (y / d * (2 * exp (y / 2)) / (2 * π) ^ 2)) ?_
    filter_upwards [eventually_cofinite_ne 0] with m hm
    have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [norm_norm, div_mul_div_comm, mul_one, le_div_iff₀ (by positivity), ← sq_abs (m : ℝ), ← mul_pow]
    exact (rampCoef_bounds d0 d1 y0 m).2
  refine ⟨fun s => G s, rampCoef d y, cG.comp (AddCircle.continuous_mk' 1), sm, fun s => ?_, fun s k hk => ?_, ?_, fun m hm => ?_⟩
  · have := has_pointwise_sum_fourier_series_of_summable (f := F) (co ▸ sm.of_norm) s
    rw [co] at this
    simpa [F] using this
  · have : (s : AddCircle (1 : ℝ)) = (s - k : ℝ) := by
      rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (x := (k : ℝ)) _).2 ⟨k, by simp⟩, sub_zero]
    rw [this, val _ ⟨(abs_le.1 hk).1, by linarith [(abs_le.1 hk).2]⟩]
    exact exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left _ _) y0.le)
  · have := (rampCoef_bounds d0 d1 y0 0).1
    simp only [Int.cast_zero, mul_zero, sub_zero, Complex.norm_real, Real.norm_of_nonneg y0.le] at this
    nlinarith
  · have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
    rw [le_div_iff₀ (by positivity), abs_of_pos y0, mul_comm _ y]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (rampCoef_bounds d0 d1 y0 m).1
    simpa [abs_mul, abs_of_pos pi_pos] using Complex.abs_im_le_norm (y - 2 * π * Complex.I * m)

theorem above {d : ℝ} (d0 : 0 < d) (d1 : d < 1) (y : ℝ) : ∃ g c, Above y (shc (y / 2) / (1 - d)) g c := by
  rcases lt_trichotomy y 0 with h | rfl | h
  · obtain ⟨g, c, a⟩ := above_pos d0 d1 (neg_pos.2 h)
    exact ⟨_, _, by simpa [neg_div, shc_neg] using a.neg⟩
  · exact ⟨_, _, above_zero (by rw [le_div_iff₀ (by linarith)]; simp [shc, d0.le])⟩
  · exact above_pos d0 d1 h

end Glaze.Game.Qty
