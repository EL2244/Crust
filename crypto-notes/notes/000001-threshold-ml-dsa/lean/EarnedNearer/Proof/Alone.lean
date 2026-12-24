import EarnedNearer.Proof.One
import RimeCapped.Proof.Prices.Run
/-! # The cost of one release, at any shape -/
noncomputable section
namespace EarnedNearer
open Classical Finset MeasureTheory ProbabilityTheory Real Common RimeCapped
open Smoothing (epsM dualVar red)
open Subgaussian (pi)
open scoped ENNReal Matrix

theorem alone : Alone := by
  intro k ι _ _ _ A V κ h0 M g t F hV G w v p hc hp
  obtain ⟨hM, ha, hd⟩ := F.orders
  have M0 := zero_lt_one.trans hM
  have a0 : 0 ≤ κ.a := zero_le_two.trans ha
  have h := F.half hV G
  have e1 := sub_pos.2 h.lt; have Q := vol_pos (k := k)
  have en0 : 0 ≤ κ.en := by linarith [F.e1_ge, F.e1_le_en]
  have hb (y) := (hp y).1
  have pt (y) := point_bounds ha hd (hb y).1 (hb y).2.1 (hb y).2.2 (hp y).2
  have Z0 := h.mass_pos v w
  have U0 := kept_pos F hV G w hc hb
  have ramp {H : ℝ → ℝ} (r : Ramp H) : ∑' y, ENNReal.ofReal (weight A V v w y * H (theta V M v y)) ≤
      .ofReal (κ.en * κ.meanOf M H (len V v) * ∑' y, weight A V v w y) := by
    simp only [ENNReal.ofReal_mul (weight_nonneg _ _ _ _ _)]
    have m0 := r.meanOf_nonneg κ M (len V v)
    refine (tsum_ramp_le F hV G v w r).trans ?_
    rw [← ENNReal.ofReal_mul' m0, mul_right_comm]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_
      (mul_le_mul_of_nonneg_left (h.le_mass h.self v w) en0)) m0)
    rw [Choice.en]; field_simp
  have moved {c : ℝ} (hc : 0 ≤ c) (u : ι → ℝ) : ∑' y, ENNReal.ofReal (c * weight A V u w y) ≤ .ofReal (κ.en * c * ∑' y, weight A V v w y) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg hc (weight_nonneg _ _ _ _ _)) ((summable_weight hV u w).mul_left c),
      tsum_mul_left, mul_comm κ.en, mul_assoc]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ((h.mass_le h.self u w).trans (le_of_eq_of_le ?_
      (mul_le_mul F.e1_le_en (h.le_mass h.self v w) (by positivity) en0))) hc)
    rw [Choice.e1]; field_simp
  obtain ⟨-, -, R⟩ := release_price (P := weighted fun y : ι → ℤ => if A *ᵥ red y = w then phi V (fun j => y j) * p y else 0)
    (P' := weighted (weight A V v w)) (weight A V v w) (fun y => p y * exp (-theta V M v y)) (fun y => max (theta V M v y) 0)
    (fun y => clipped κ.a (theta V M v y)) (fun y => exp (-theta V M v y)) (δ := κ.clip M (len V v)) (weight_nonneg _ _ _ _)
    (fun y => (band_bounds (hb y)).1) (fun y => (pt y).1) (fun _ => le_max_right _ _) (fun _ => (ramp_clipped a0).nonneg _)
    (fun _ => (exp_pos _).le) hd ha (mul_nonneg en0 (ramp_max.meanOf_nonneg κ M _)) (mul_nonneg en0 M0.le)
    (mul_nonneg en0 ((ramp_clipped a0).meanOf_nonneg κ M _)) (A4 := κ.en * (M ^ 2 * exp (len V v ^ 2))) (by positivity)
    (fun y => (pt y).2.1) (fun y => (pt y).2.2) (summable_weight hV v w) Z0 (ramp ramp_max)
    (by simp only [weight_mul_exp hV M0]; exact moved M0.le 0) (ramp (ramp_clipped a0))
    (by simp only [weight_mul_exp_sq hV M0]; exact moved (by positivity) _) (by rw [clip_eq]; ring) hc
  refine (R (fun y => ?_) (h.ideal_apply v w)).trans_eq ?_
  · rw [real_apply F hV G w hc hb, h.ideal_apply, ← ENNReal.ofReal_mul (div_nonneg (weight_nonneg _ _ _ _ _) Z0.le)]
    congr 1
    field_simp
  · rw [releaseCost_eq]
    refine congrArg (fun t => ENNReal.ofReal (exp (min t _))) ?_
    generalize κ.meanOf M (clipped κ.a) (len V v) = m, exp (2 * κ.a * κ.clip M (len V v)) = E, exp (len V v ^ 2) = E'
    field_simp
end EarnedNearer
