import LowerBounds.Squares.Witness.Fine

/-!
# One attempt with the rounded nonce is close to its normal simulation
-/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 512

noncomputable section

namespace LowerBounds.Squares.Witness

open MeasureTheory ProbabilityTheory LowerBounds.Squares Classical
open scoped ENNReal NNReal

variable {n : Type} [Fintype n] (ν : n → ℝ)

/-- The density of the response for the nonce `X`. -/
def dn (X z : n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ellN X (fun _ => 1) (fun _ => 2) (z + back (fun _ => 1) (fun _ => 2) ν)))
/-- Its mean over short normal nonces, at short responses. -/
def good : (n → ℝ) → ℝ≥0∞ := (ball 2).indicator fun z => ∫⁻ X in ball 1, dn ν X z ∂normal fun _ => 1

lemma measurable_dn : Measurable fun q : (n → ℝ) × (n → ℝ) => dn ν q.2 q.1 := by unfold dn ellN ell; fun_prop
lemma measurable_dn_fine : Measurable fun q : (n → ℝ) × (n → ℝ) => dn ν (fine q.2) q.1 := by
  unfold dn ellN ell; fun_prop
lemma measurable_good : Measurable (good ν) :=
  Measurable.indicator (measurable_dn ν).lintegral_prod_right' (measurableSet_ball 2)

lemma tilt_dn (X : n → ℝ) {φ : (n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (logRatio (fun _ => 1) X ν)) * φ (X + ν + g) ∂normal (fun _ => 1) =
      ∫⁻ z, dn ν X z * φ z ∂normal fun _ => 2 :=
  tilt_is_shift (fun _ => one_pos) (fun _ => one_pos) (fun _ => one_add_one_eq_two) X ν hφ

lemma lintegral_dn (z : n → ℝ) : ∫⁻ X, dn ν X z ∂normal (fun _ => 1) = 1 := by
  unfold dn
  generalize z + back (fun _ => 1) (fun _ => 2) ν = y
  have : ∀ X, ellN X (fun _ => 1) (fun _ => 2) y = 0 + ellN (fun i => y i / 2) (fun _ => 1 / 2) (fun _ => 1) X :=
    fun X => by
      rw [zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ell]; push_cast; norm_num; ring
  simp only [this]
  rw [lintegral_exp_add_ellN 0 _ (fun _ => by norm_num) fun _ => one_pos]
  simp

lemma lintegral_tilt_one : ∫⁻ X, ENNReal.ofReal (Real.exp (logRatio (fun _ => 1) X ν)) ∂normal (fun _ => 1) = 1 := by
  have : ∀ X, logRatio (fun _ => 1) X ν = 0 + ellN (-ν) (fun _ => 1) (fun _ => 1) X := fun X => by
    rw [zero_add, logRatio, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ell, Pi.neg_apply]; push_cast; norm_num; ring
  simp only [this]
  rw [lintegral_exp_add_ellN 0 _ (fun _ => one_pos) fun _ => one_pos]
  simp

lemma good_le_one (z : n → ℝ) : good ν z ≤ 1 :=
  (Set.indicator_le_self _ _ z).trans ((setLIntegral_le_lintegral _ _).trans (lintegral_dn ν z).le)

variable {ν} (hK : Fintype.card n = 2816) (hν : relSq (fun _ => 1) ν ≤ (1 / 2 ^ 22) ^ 2)
include hK hν

lemma abs_shift_le (i : n) : |ν i| ≤ 1 :=
  abs_le.mpr (abs_le_of_sq_le_sq' ((coord_le one_pos hν i).trans (by norm_num)) zero_le_one)

lemma good_le_fine (z : n → ℝ) :
    ENNReal.ofReal (Real.exp (-(2 ^ 23 * δ))) * good ν z ≤ ∫⁻ X, dn ν (fine X) z ∂normal fun _ => 1 := by
  have d0 := δ_pos
  by_cases hz : z ∈ ball 2
  swap; · simp [good, Set.indicator_of_notMem hz]
  rw [good, Set.indicator_of_mem hz, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' (measurableSet_ball 1) fun X hX => ?_).trans (setLIntegral_le_lintegral _ _)
  rw [dn, dn, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have e0 : -(2 ^ 23 * δ) ≤ ∑ _i : n, -(1600 * δ) := by simp [hK]; nlinarith
  refine (add_le_add e0 le_rfl).trans ?_
  rw [ellN, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have x1 := abs_le_of_sq_le_sq' (show X i ^ 2 ≤ 200 ^ 2 by simpa using coord_le one_pos hX i) (by norm_num)
  have z1 := abs_le_of_sq_le_sq' (show z i ^ 2 ≤ 300 ^ 2 from (coord_le two_pos hz i).trans (by norm_num)) (by norm_num)
  have q1 := abs_le.mp (round_close (abs_le.mpr x1)).1
  have n1 := abs_le.mp (abs_shift_le hK hν i)
  have d1 : δ ≤ 1 := by norm_num [δ]
  simp only [ell, fine, back, Pi.add_apply]
  push_cast
  generalize real (round (X i)) = q at *
  nlinarith [mul_nonneg (sub_nonneg.mpr q1.1) (show 0 ≤ 510 + (z i - 2 * ν i - (q + X i) / 2) by linarith),
    mul_nonneg (sub_nonneg.mpr q1.2) (show 0 ≤ 510 - (z i - 2 * ν i - (q + X i) / 2) by linarith)]

lemma good_mass : 1 ≤ ∫⁻ z, good ν z ∂(normal fun _ => 2) + ENNReal.ofReal (1 / 2 ^ 400) + ENNReal.ofReal (1 / 2 ^ 400) := by
  have a1 : ∫⁻ z, ∫⁻ X in (ball 1)ᶜ, dn ν X z ∂(normal fun _ : n => 1) ∂(normal fun _ : n => 2) ≤ ENNReal.ofReal (1 / 2 ^ 400) := by
    rw [lintegral_lintegral_swap (measurable_dn ν).aemeasurable]
    have := tail_small hK one_pos (x := ν) (hν.trans (by norm_num)) (G := fun _ => 1) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at this
    refine le_trans (lintegral_mono fun X => ?_) this
    have t := tilt_dn ν X (φ := fun _ => 1) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at t
    rw [← t]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((logRatio_le_linear (fun _ => one_pos) _ _).trans ?_))
    simp only [mul_comm, le_refl]
  have a2 : ∀ z, 1 ≤ good ν z + ∫⁻ X in (ball 1)ᶜ, dn ν X z ∂(normal fun _ : n => 1) + (ball 2)ᶜ.indicator 1 z := fun z => by
    by_cases hz : z ∈ ball 2
    · rw [good, Set.indicator_of_mem hz, lintegral_add_compl _ (measurableSet_ball 1), lintegral_dn]; exact le_self_add
    · rw [Set.indicator_of_mem (show z ∈ (ball 2)ᶜ from hz)]; exact le_add_self
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(normal fun _ : n => 2) := by simp
    _ ≤ _ := lintegral_mono a2
    _ ≤ _ := by
      rw [lintegral_add_right _ (measurable_one.indicator (measurableSet_ball 2).compl), lintegral_add_left (measurable_good ν),
        lintegral_indicator_one (measurableSet_ball 2).compl]
      exact add_le_add (add_le_add le_rfl a1) (ball_compl_le hK two_pos)

lemma fail_mass : ENNReal.ofReal (1 / 2 - 1 / 2 ^ 167) ≤
    ∫⁻ X, ENNReal.ofReal (1 - 1 / 2 * Real.exp (logRatio (fun _ => 1) (fine X) ν)) ∂normal fun _ : n => 1 := by
  have d0 := δ_pos
  have pm : Measurable fun X : n → ℝ => 1 / 2 * Real.exp (logRatio (fun _ => 1) (fine X) ν) := by
    unfold logRatio; fun_prop
  have b1 : ∀ X, 1 ≤ ENNReal.ofReal (1 - 1 / 2 * Real.exp (logRatio (fun _ => 1) (fine X) ν)) +
      ENNReal.ofReal (1 / 2 + 1 / 2 ^ 168) * ENNReal.ofReal (Real.exp (logRatio (fun _ => 1) X ν)) +
      (ball 1)ᶜ.indicator 1 X := fun X => by
    by_cases hX : X ∈ ball 1
    swap; · rw [Set.indicator_of_mem (show X ∈ (ball 1)ᶜ from hX)]; exact le_add_self
    refine le_trans ?_ le_self_add
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sub_nonneg.mpr (show 1 / 2 * Real.exp (logRatio (fun _ => 1) (fine X) ν) ≤ 1 from test_fine hK hν _))
      (by positivity), ENNReal.one_le_ofReal]
    have c1 : logRatio (fun _ => 1) (fine X) ν ≤ logRatio (fun _ => 1) X ν + 2 ^ 14 * δ := by
      have e0 : ∑ _i : n, 3 * δ ≤ 2 ^ 14 * δ := by simp [hK]; nlinarith
      refine le_trans ?_ (add_le_add le_rfl e0)
      simp only [logRatio, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have q1 := abs_le.mp (round_close (abs_le.mpr (abs_le_of_sq_le_sq'
        (show X i ^ 2 ≤ 200 ^ 2 by simpa using coord_le one_pos hX i) (by norm_num)))).1
      have n1 := abs_le.mp (abs_shift_le hK hν i)
      simp only [fine]; push_cast
      nlinarith [mul_nonneg (sub_nonneg.mpr q1.1) (sub_nonneg.mpr n1.1),
        mul_nonneg (sub_nonneg.mpr q1.2) (sub_nonneg.mpr n1.2)]
    have c2 : Real.exp (2 ^ 14 * δ) ≤ 1 + 1 / 2 ^ 167 :=
      (Real.exp_bound_div_one_sub_of_interval (by positivity) (by norm_num [δ])).trans (by norm_num [δ])
    have c3 := Real.exp_le_exp.mpr c1
    rw [Real.exp_add] at c3
    have c4 := c3.trans (mul_le_mul_of_nonneg_left c2 (Real.exp_pos (logRatio (fun _ => 1) X ν)).le)
    have c5 : (1 / 2 + 1 / 2 ^ 168 : ℝ) = 1 / 2 * (1 + 1 / 2 ^ 167) := by norm_num
    rw [c5]
    generalize (1 + 1 / 2 ^ 167 : ℝ) = u at *
    linarith
  have b2 : (1 : ℝ≥0∞) ≤ ∫⁻ X, ENNReal.ofReal (1 - 1 / 2 * Real.exp (logRatio (fun _ => 1) (fine X) ν)) ∂(normal fun _ : n => 1) +
      ENNReal.ofReal (1 / 2 + 1 / 2 ^ 168) + ENNReal.ofReal (1 / 2 ^ 400) := by
    have m1 : Measurable fun X : n → ℝ => ENNReal.ofReal (Real.exp (logRatio (fun _ => 1) X ν)) := by
      unfold logRatio; fun_prop
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(normal fun _ : n => 1) := by simp
      _ ≤ _ := lintegral_mono b1
      _ ≤ _ := by
        rw [lintegral_add_right _ (measurable_one.indicator (measurableSet_ball 1).compl),
          lintegral_add_left (by fun_prop), lintegral_const_mul _ m1, lintegral_tilt_one, mul_one,
          lintegral_indicator_one (measurableSet_ball 1).compl]
        exact add_le_add le_rfl (ball_compl_le hK one_pos)
  rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)] at b2
  refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (1 / 2 + 1 / 2 ^ 168 + 1 / 2 ^ 400))
    ENNReal.ofReal_ne_top).mp (le_trans ?_ b2)
  rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_le_one]
  norm_num

/-- One attempt with the rounded nonce and its normal simulation share almost all their mass. -/
theorem common_part :
    ∃ lam : Measure (Bool × (n → ℝ)),
      (∀ s, MeasurableSet s →
        lam s ≤ ∫⁻ X, attempt (fun _ => 1) (fun _ => 1) (1 / 2) (fine X) ν s ∂normal fun _ => 1) ∧
      lam ≤ outcome (fun _ => 2) (1 / 2) 0 ∧ ENNReal.ofReal (1 - 1 / 2 ^ 165) ≤ lam Set.univ := by
  have d0 := δ_pos
  have gm := measurable_good ν
  have em2 := measurable_dn_fine ν
  have g2 := good_le_fine hK hν
  have g3 := good_mass hK hν
  have f1 := fail_mass hK hν
  have pm : Measurable fun X : n → ℝ => 1 / 2 * Real.exp (logRatio (fun _ => 1) (fine X) ν) := by
    unfold logRatio; fun_prop
  have h2 : 1 - 2 ^ 23 * δ ≤ Real.exp (-(2 ^ 23 * δ)) := by linarith [Real.add_one_le_exp (-(2 ^ 23 * δ))]
  have κ1 : Real.exp (-(2 ^ 23 * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  generalize Real.exp (-(2 ^ 23 * δ)) = κ at *
  have mk : Measurable (Prod.mk true : (n → ℝ) → Bool × (n → ℝ)) := by fun_prop
  refine ⟨((normal fun _ : n => 2).withDensity fun z => ENNReal.ofReal (1 / 2) * (ENNReal.ofReal κ * good ν z)).map (Prod.mk true) +
    ENNReal.ofReal (1 / 2 - 1 / 2 ^ 167) • Measure.dirac (false, 0), fun s hs => ?_, ?_, ?_⟩
  · have sm : Measurable fun z : n → ℝ => s.indicator (1 : Bool × (n → ℝ) → ℝ≥0∞) (true, z) :=
      (measurable_one.indicator hs).comp mk
    have e1 : ∀ X, attempt (fun _ => 1) (fun _ => 1) (1 / 2) (fine X) ν s =
        ENNReal.ofReal (1 / 2) * ∫⁻ z, dn ν (fine X) z * s.indicator 1 (true, z) ∂(normal fun _ : n => 2) +
        ENNReal.ofReal (1 - 1 / 2 * Real.exp (logRatio (fun _ => 1) (fine X) ν)) * Measure.dirac (false, 0) s := by
      intro X
      rw [← tilt_dn ν _ sm, lintegral_const_mul _ (by fun_prop), ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), attempt,
        Measure.add_apply, Measure.smul_apply, Measure.smul_apply, ← lintegral_indicator_one hs,
        lintegral_map (measurable_one.indicator hs) (by fun_prop)]
      rfl
    have m3 : Measurable fun q : (n → ℝ) × (n → ℝ) => dn ν (fine q.2) q.1 * s.indicator 1 (true, q.1) :=
      em2.mul (sm.comp measurable_fst)
    simp_rw [e1]
    rw [lintegral_add_right _ (by fun_prop), lintegral_mul_const _ (by fun_prop), Measure.add_apply, Measure.smul_apply,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_lintegral_swap m3.aemeasurable,
      ← lintegral_indicator_one hs, lintegral_map (measurable_one.indicator hs) mk,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) sm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine add_le_add (lintegral_mono fun z => ?_) (mul_le_mul_left f1 _)
    have m4 : Measurable fun y : n → ℝ => dn ν (fine y) z := by unfold dn ellN ell; fun_prop
    rw [Pi.mul_apply, mul_assoc, lintegral_mul_const _ m4]
    exact mul_le_mul_right (mul_le_mul_left (g2 z) _) _
  · rw [outcome]
    simp only [zero_add]
    refine add_le_add ?_ fun s => mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num)) _
    rw [← Measure.map_smul _ mk.aemeasurable, ← withDensity_const]
    refine Measure.map_mono (withDensity_mono (ae_of_all _ fun z => ?_)) mk
    exact mul_le_of_le_one_right' (mul_le_one' (ENNReal.ofReal_le_one.mpr κ1) (good_le_one ν z))
  · rw [Measure.add_apply, Measure.map_apply mk MeasurableSet.univ, Set.preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    have h1 : ENNReal.ofReal (1 - 1 / 2 ^ 399) ≤ ∫⁻ z, good ν z ∂(normal fun _ : n => 2) := by
      rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)] at g3
      refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (1 / 2 ^ 400 + 1 / 2 ^ 400))
        ENNReal.ofReal_ne_top).mp (le_trans ?_ g3)
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_le_one]
      norm_num
    refine le_trans ?_ (add_le_add (mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) h1) _) le_rfl)
    rw [← ENNReal.ofReal_mul (by norm_num [δ]), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num [δ]) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num [δ])

end LowerBounds.Squares.Witness

end
