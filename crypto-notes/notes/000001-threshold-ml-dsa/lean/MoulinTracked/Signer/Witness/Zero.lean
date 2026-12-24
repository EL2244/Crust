import MoulinTracked.Signer.Witness.Statement
import MoulinTracked.Witness.Rejection
/-! # A nonce of 0 fails the rejection theorem -/
noncomputable section
namespace MoulinTracked.Signer.Witness
open Common Finset MeasureTheory ProbabilityTheory MoulinTracked.Rejection MoulinTracked.Rejection.Witness
open Moulin.Rejection (real dot Test Shown)
open scoped ENNReal NNReal

def above : Set (Shown 1) := {o | o.1 = 1 ∧ 0 < o.2.1 0}
theorem above_meas : MeasurableSet above :=
  (measurable_fst (measurableSet_singleton 1)).inter
    (measurableSet_lt measurable_const ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)))
theorem chance_zero {Pub Sec : Type} {m : ℕ} [MeasurableSpace Pub] [MeasurableSingletonClass Pub] [Fintype Pub] [Fintype Sec]
    [Nonempty Pub] [Nonempty Sec] (hm : 0 < m) (v s : ℝ) (T : Test Unit 1) :
    chance (⟨fun _ _ _ => 0, v, s⟩ : Rejection.Source Pub Sec m) (fun _ => T) (once hm) 1 {h | h.2 0 ∈ above} =
      ENNReal.ofReal (T.p () 0 0) * gaussianReal 0 (√(v / s) ^ 2).toNNReal (Set.Ioi (-(T.ν ()).1 0)) := by
  set N : Rejection.Source Pub Sec m := ⟨fun _ _ _ => 0, v, s⟩
  have hS : MeasurableSet {h : View Unit Pub 1 1 1 | h.2 0 ∈ above} := ((measurable_pi_apply 0).comp measurable_snd) above_meas
  have step : attempt N T () 0 above =
      ENNReal.ofReal (T.p () 0 0) * gaussianReal 0 (√(v / s) ^ 2).toNNReal (Set.Ioi (-(T.ν ()).1 0)) := by
    simp only [attempt, Fin.sum_univ_one, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    rw [Measure.map_apply (by fun_prop) above_meas, Measure.dirac_apply' _ above_meas,
      Set.indicator_of_notMem (by simp [above]), mul_zero, add_zero]
    congr 1
    have pre : (fun ε : Moulin.Rejection.RealPair => ((Fin.succ (0 : Fin 1), real 0 + T.ν () + ε) : Shown 1)) ⁻¹' above =
        (Function.eval 0 ⁻¹' Set.Ioi (-(T.ν ()).1 0)) ×ˢ Set.univ := by
      ext ε; simp [above, real, neg_lt_iff_pos_add']
    rw [pre, Rejection.noise]
    unfold normal
    rw [Measure.prod_prod, measure_univ, mul_one, ← Measure.map_apply (measurable_pi_apply 0) measurableSet_Ioi,
      (measurePreserving_eval (fun _ : Fin (5 * 256) => gaussianReal 0 (√(v / s) ^ 2).toNNReal) 0).map_eq]
  have one (α β) : history N (fun _ => T) (once hm) α β 1 {h | h.2 0 ∈ above} =
      ENNReal.ofReal (T.p () 0 0) * gaussianReal 0 (√(v / s) ^ 2).toNNReal (Set.Ioi (-(T.ν ()).1 0)) := by
    have next (h : View Unit Pub 1 1 0) : Measurable fun o : Shown 1 => ((h.1, Fin.snoc h.2 o) : View Unit Pub 1 1 1) :=
      measurable_const.prodMk (Measurable.of_eval fun i => by
        refine Fin.lastCases ?_ (fun j => j.elim0) i; simp only [Fin.snoc_last]; exact measurable_id)
    have e0 : history N (fun _ => T) (once hm) α β 0 = .dirac (((), α), Fin.elim0) := Measure.map_dirac' (by fun_prop) _
    rw [history, e0, Measure.dirac_bind (measurable_of_countable _), Measure.map_apply (next _) hS]
    exact step
  simp only [chance, one, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_comm, mul_div_assoc, ENNReal.div_self (by simp) (by finiteness), mul_one]
/-- The normal part of the dither falls in a strip of width 710 below 0 with chance 0.005 at least. -/
theorem strip {w : ℝ≥0} (h1 : (53000 : ℝ) ^ 2 ≤ w) (h2 : (w : ℝ) ≤ 54000 ^ 2) :
    ENNReal.ofReal 0.005 ≤ gaussianReal 0 w (Set.Ioc (-710) 0) := by
  have w0 : (0 : ℝ) < w := lt_of_lt_of_le (by norm_num) h1
  rw [gaussianReal_apply _ (fun e => by simp [e] at w0)]
  refine le_trans (le_of_eq ?_) (setLIntegral_mono' (f := fun _ => ENNReal.ofReal (0.005 / 710)) measurableSet_Ioc fun x hx => ?_)
  · rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  · refine ENNReal.ofReal_le_ofReal ?_
    have r : √(2 * Real.pi * w) ≤ 140000 := Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [Real.pi_lt_d2, Real.pi_pos]⟩
    have r0 : 0 < √(2 * Real.pi * w) := Real.sqrt_pos.2 (by positivity)
    have e : (0.99 : ℝ) ≤ Real.exp (-(x - 0) ^ 2 / (2 * w)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      have : (x - 0) ^ 2 / (2 * w) ≤ 0.01 := by rw [div_le_iff₀ (by positivity)]; nlinarith [hx.1, hx.2]
      rw [neg_div]; linarith
    exact le_trans (by norm_num) (mul_le_mul (inv_anti₀ r0 r) e (by norm_num) (by positivity))
theorem needed : Needed := fun H => by
  have B := H 1 le_rfl Unit Unit 1 (fun _ => clipped zero18 710 0.0546) (fun _ => 0.0546)
    (fun _ => ⟨by norm_num, le_rfl, fair _ (by norm_num) (by norm_num) (by norm_num [zero18]), flat _ (by norm_num) (by norm_num)⟩)
    (once (by norm_num)) 1 1 ⟨rfl, rfl⟩ (fun h => by simp [used, once]) {h | h.2 0 ∈ above}
    (((measurable_pi_apply 0).comp measurable_snd) above_meas)
  unfold zero18 at B
  rw [chance_zero, chance_zero] at B
  set w := (√((477308375200 : ℝ) / 165) ^ 2).toNNReal
  have hw : (w : ℝ) = 477308375200 / 165 := by
    simp only [w]; rw [Real.sq_sqrt (by norm_num), Real.coe_toNNReal _ (by norm_num)]
  have δ := strip (w := w) (by rw [hw]; norm_num) (by rw [hw]; norm_num)
  have split : gaussianReal 0 w (Set.Ioi (-710)) = gaussianReal 0 w (Set.Ioc (-710) 0) + gaussianReal 0 w (Set.Ioi 0) := by
    rw [← measure_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi, Set.Ioc_union_Ioi_eq_Ioi (by norm_num)]
  simp only [clipped, Test.ideal, level, Prod.fst_zero, Pi.zero_apply, neg_zero] at B
  rw [split] at B
  obtain ⟨h, h0, h1, eh⟩ : ∃ h : ℝ, 0 ≤ h ∧ h ≤ 1 ∧ gaussianReal 0 w (Set.Ioi 0) = .ofReal h :=
    ⟨_, ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one),
      (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm⟩
  rw [eh] at B
  have θ : (0.998 : ℝ) ≤ Real.exp (min (theta (⟨fun _ _ _ => 0, 477308375200, 165⟩ : Rejection.Source Lines.p18.Public Lines.p18.Secret 238)
      (level 710) 0) (9 * 0.0546)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    have z : dot (real 0) (level 710) = 0 := by simp [dot, real]
    rw [theta, z, dot_level, min_eq_left (by norm_num)]; norm_num
  have low := (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left θ (by norm_num : (0 : ℝ) ≤ 1 / 2)))
    (add_le_add δ le_rfl)).trans B
  have y : (1 / 2 * h) ^ ((1680 - 1) / 1680 : ℝ) ≤ 1 / 2 * h + 1 / 1680 := by
    have := Real.geom_mean_le_arith_mean2_weighted (w₁ := (1680 - 1) / 1680) (w₂ := 1 / 1680) (p₁ := 1 / 2 * h) (p₂ := 1)
      (by norm_num) (by norm_num) (by positivity) zero_le_one (by norm_num)
    rw [Real.one_rpow, mul_one] at this; linarith
  have up : ENNReal.ofReal 1.0001 * (ENNReal.ofReal (1 / 2) * .ofReal h) ^ ((1680 - 1) / 1680 : ℝ) + .ofReal 0.0001 ≤
      .ofReal (1.0001 * (1 / 2 * h + 1 / 1680) + 0.0001) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have := low.trans up
  rw [← ENNReal.ofReal_add (by norm_num) h0, ← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  linarith
end MoulinTracked.Signer.Witness
