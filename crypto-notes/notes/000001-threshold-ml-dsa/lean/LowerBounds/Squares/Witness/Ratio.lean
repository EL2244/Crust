import LowerBounds.Squares.Witness.Price

/-!
# An engine that meets the hypotheses of the price at the ratio 160

The engine of `Price`, with honest noise of variance `1 / 160`, the ratio of Moulin's theorem. One attempt with the rounded nonce
is close to its normal simulation, for shifts of length at most `2 ^ (-22)`. So the price applies, and asks for 3.66 squares a shown
coordinate of a pass.
-/

set_option linter.unusedSectionVars false
set_option exponentiation.threshold 512

noncomputable section

namespace LowerBounds.Squares.Witness.Ratio

open MeasureTheory ProbabilityTheory LowerBounds.Squares Classical
open scoped ENNReal NNReal

variable {n : Type} [Fintype n] (ν : n → ℝ)

/-- The density of the response for the nonce `X`. -/
def dn (X z : n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (ellN X (fun _ => 1 / 160) (fun _ => 161 / 160) (z + back (fun _ => 1) (fun _ => 161 / 160) ν)))
/-- Its mean over short normal nonces, at short responses. -/
def good : (n → ℝ) → ℝ≥0∞ := (ball (161 / 160)).indicator fun z => ∫⁻ X in ball 1, dn ν X z ∂normal fun _ => 1

lemma measurable_dn : Measurable fun q : (n → ℝ) × (n → ℝ) => dn ν q.2 q.1 := by unfold dn ellN ell; fun_prop
lemma measurable_dn_fine : Measurable fun q : (n → ℝ) × (n → ℝ) => dn ν (fine q.2) q.1 := by
  unfold dn ellN ell; fun_prop
lemma measurable_good : Measurable (good ν) :=
  Measurable.indicator (measurable_dn ν).lintegral_prod_right' (measurableSet_ball (161 / 160))

lemma tilt_dn (X : n → ℝ) {φ : (n → ℝ) → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ g, ENNReal.ofReal (Real.exp (logRatio (fun _ => 1) X ν)) * φ (X + ν + g) ∂normal (fun _ => 1 / 160) =
      ∫⁻ z, dn ν X z * φ z ∂normal fun _ => 161 / 160 :=
  tilt_is_shift (fun _ => one_pos) (fun _ => by norm_num) (fun _ => by norm_num) X ν hφ

lemma lintegral_dn (z : n → ℝ) : ∫⁻ X, dn ν X z ∂normal (fun _ => 1) = 1 := by
  unfold dn
  generalize z + back (fun _ => 1) (fun _ => 161 / 160) ν = y
  have : ∀ X, ellN X (fun _ => 1 / 160) (fun _ => 161 / 160) y =
      0 + ellN (fun i => y i * 160 / 161) (fun _ => 1 / 161) (fun _ => 1) X :=
    fun X => by
      rw [zero_add]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [ell]; push_cast; norm_num; ring
  simp only [this]
  rw [lintegral_exp_add_ellN 0 _ (fun _ => by norm_num) fun _ => one_pos]
  simp

lemma good_le_one (z : n → ℝ) : good ν z ≤ 1 :=
  (Set.indicator_le_self _ _ z).trans ((setLIntegral_le_lintegral _ _).trans (lintegral_dn ν z).le)

variable {ν} (hK : Fintype.card n = 2816) (hν : relSq (fun _ => 1) ν ≤ (1 / 2 ^ 22) ^ 2)
include hK hν

lemma good_le_fine (z : n → ℝ) :
    ENNReal.ofReal (Real.exp (-(2 ^ 30 * δ))) * good ν z ≤ ∫⁻ X, dn ν (fine X) z ∂normal fun _ => 1 := by
  have d0 := δ_pos
  by_cases hz : z ∈ ball (161 / 160)
  swap; · simp [good, Set.indicator_of_notMem hz]
  rw [good, Set.indicator_of_mem hz, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono' (measurableSet_ball 1) fun X hX => ?_).trans (setLIntegral_le_lintegral _ _)
  rw [dn, dn, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
  have e0 : -(2 ^ 30 * δ) ≤ ∑ _i : n, -(200000 * δ) := by simp [hK]; nlinarith
  refine (add_le_add e0 le_rfl).trans ?_
  rw [ellN, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have x1 := abs_le_of_sq_le_sq' (show X i ^ 2 ≤ 200 ^ 2 by simpa using coord_le one_pos hX i) (by norm_num)
  have z1 := abs_le_of_sq_le_sq' (show z i ^ 2 ≤ 201 ^ 2 from (coord_le (by norm_num) hz i).trans (by norm_num)) (by norm_num)
  have q1 := abs_le.mp (round_close (abs_le.mpr x1)).1
  have n1 := abs_le.mp (abs_shift_le hK hν i)
  have d1 : δ ≤ 1 := by norm_num [δ]
  simp only [ell, fine, back, Pi.add_apply]
  push_cast
  generalize real (round (X i)) = q at *
  have e1 : ∀ w : ℝ, w / (2 * (1 / 160)) = 80 * w := fun w => by ring
  simp only [e1, div_one]
  linarith [mul_nonneg (sub_nonneg.mpr q1.1) (show 0 ≤ 410 + (z i - 161 / 160 * ν i - (q + X i) / 2) by linarith),
    mul_nonneg (sub_nonneg.mpr q1.2) (show 0 ≤ 410 - (z i - 161 / 160 * ν i - (q + X i) / 2) by linarith)]

lemma good_mass : 1 ≤ ∫⁻ z, good ν z ∂(normal fun _ => 161 / 160) + ENNReal.ofReal (1 / 2 ^ 400) + ENNReal.ofReal (1 / 2 ^ 400) := by
  have a1 : ∫⁻ z, ∫⁻ X in (ball 1)ᶜ, dn ν X z ∂(normal fun _ : n => 1) ∂(normal fun _ : n => 161 / 160) ≤ ENNReal.ofReal (1 / 2 ^ 400) := by
    rw [lintegral_lintegral_swap (measurable_dn ν).aemeasurable]
    have := tail_small hK one_pos (x := ν) (hν.trans (by norm_num)) (G := fun _ => 1) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at this
    refine le_trans (lintegral_mono fun X => ?_) this
    have t := tilt_dn ν X (φ := fun _ => 1) measurable_const
    simp only [mul_one, lintegral_const, measure_univ] at t
    rw [← t]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ((logRatio_le_linear (fun _ => one_pos) _ _).trans ?_))
    simp only [mul_comm, le_refl]
  have a2 : ∀ z, 1 ≤ good ν z + ∫⁻ X in (ball 1)ᶜ, dn ν X z ∂(normal fun _ : n => 1) + (ball (161 / 160))ᶜ.indicator 1 z := fun z => by
    by_cases hz : z ∈ ball (161 / 160)
    · rw [good, Set.indicator_of_mem hz, lintegral_add_compl _ (measurableSet_ball 1), lintegral_dn]; exact le_self_add
    · rw [Set.indicator_of_mem (show z ∈ (ball (161 / 160))ᶜ from hz)]; exact le_add_self
  calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂(normal fun _ : n => 161 / 160) := by simp
    _ ≤ _ := lintegral_mono a2
    _ ≤ _ := by
      rw [lintegral_add_right _ (measurable_one.indicator (measurableSet_ball (161 / 160)).compl), lintegral_add_left (measurable_good ν),
        lintegral_indicator_one (measurableSet_ball (161 / 160)).compl]
      exact add_le_add (add_le_add le_rfl a1) (ball_compl_le hK (by norm_num))

/-- One attempt with the rounded nonce and its normal simulation share almost all their mass. -/
theorem common_part :
    ∃ lam : Measure (Bool × (n → ℝ)),
      (∀ s, MeasurableSet s →
        lam s ≤ ∫⁻ X, attempt (fun _ => 1) (fun _ => 1 / 160) (1 / 2) (fine X) ν s ∂normal fun _ => 1) ∧
      lam ≤ outcome (fun _ => 161 / 160) (1 / 2) 0 ∧ ENNReal.ofReal (1 - 1 / 2 ^ 162) ≤ lam Set.univ := by
  have d0 := δ_pos
  have gm := measurable_good ν
  have em2 := measurable_dn_fine ν
  have g2 := good_le_fine hK hν
  have g3 := good_mass hK hν
  have f1 := fail_mass hK hν
  have pm : Measurable fun X : n → ℝ => 1 / 2 * Real.exp (logRatio (fun _ => 1) (fine X) ν) := by
    unfold logRatio; fun_prop
  have h2 : 1 - 2 ^ 30 * δ ≤ Real.exp (-(2 ^ 30 * δ)) := by linarith [Real.add_one_le_exp (-(2 ^ 30 * δ))]
  have κ1 : Real.exp (-(2 ^ 30 * δ)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  generalize Real.exp (-(2 ^ 30 * δ)) = κ at *
  have mk : Measurable (Prod.mk true : (n → ℝ) → Bool × (n → ℝ)) := by fun_prop
  refine ⟨((normal fun _ : n => 161 / 160).withDensity fun z => ENNReal.ofReal (1 / 2) * (ENNReal.ofReal κ * good ν z)).map (Prod.mk true) +
    ENNReal.ofReal (1 / 2 - 1 / 2 ^ 167) • Measure.dirac (false, 0), fun s hs => ?_, ?_, ?_⟩
  · have sm : Measurable fun z : n → ℝ => s.indicator (1 : Bool × (n → ℝ) → ℝ≥0∞) (true, z) :=
      (measurable_one.indicator hs).comp mk
    have e1 : ∀ X, attempt (fun _ => 1) (fun _ => 1 / 160) (1 / 2) (fine X) ν s =
        ENNReal.ofReal (1 / 2) * ∫⁻ z, dn ν (fine X) z * s.indicator 1 (true, z) ∂(normal fun _ : n => 161 / 160) +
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
    have h1 : ENNReal.ofReal (1 - 1 / 2 ^ 399) ≤ ∫⁻ z, good ν z ∂(normal fun _ : n => 161 / 160) := by
      rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity)] at g3
      refine (ENNReal.add_le_add_iff_right (a := ENNReal.ofReal (1 / 2 ^ 400 + 1 / 2 ^ 400))
        ENNReal.ofReal_ne_top).mp (le_trans ?_ g3)
      rw [← ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_le_one]
      norm_num
    refine le_trans ?_ (add_le_add (mul_le_mul_right (mul_le_mul' (ENNReal.ofReal_le_ofReal h2) h1) _) le_rfl)
    rw [← ENNReal.ofReal_mul (by norm_num [δ]), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num [δ]) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num [δ])

omit hK hν
open InformationTheory MvPolynomial

/-- The engine with 200 signs a coordinate meets each hypothesis of the price at the ratio 160. -/
theorem meets {J K : ℕ} (hJ : J = 2 ^ 60) (hK : K = 2816) :
    ∃ (P : Measure (Fin J → Fin K → Pat)) (Ω : Measure (Unit × (Fin J → Bool × (Fin K → ℝ)))),
      IsProbabilityMeasure P ∧ IsProbabilityMeasure Ω ∧
      (∀ j, (2816 : ℝ) ≤ ∫ r, relSq (fun _ => 1) ((fineEngine J K).attemptNonce r j) ∂P) ∧
      (∀ r j, relSq (fun _ => 1) ((fineEngine J K).attemptNonce r j) ≤ 16384 ^ 2) ∧
      (∀ r j ν, relSq (fun _ => 1) ν ≤ (1 / 2 ^ 22) ^ 2 →
        1 / 2 * Real.exp (logRatio (fun _ => 1) ((fineEngine J K).attemptNonce r j) ν) ≤ 1) ∧
      ∀ ν : Fin J → Fin K → ℝ, (∀ j, relSq (fun _ => 1) (ν j) ≤ (1 / 2 ^ 22) ^ 2) → ∀ S, MeasurableSet S →
        (viewDist P (fineEngine J K).shown (fineEngine J K).attemptNonce (fun _ => 1) (fun _ => 1 / 160) (1 / 2) ν).real S ≤
          1 * Ω.real S ^ (1 : ℝ) + 1 / 2 ^ 100 := by
  have hK' : Fintype.card (Fin K) = 2816 := by rw [Fintype.card_fin, hK]
  have rm : Measurable fun (X : Fin K → ℝ) i => round (X i) :=
    Measurable.of_eval fun i => measurable_round.comp (measurable_pi_apply i)
  set P1 : Measure (Fin K → Pat) := (normal fun _ => 1).map fun X i => round (X i) with hP1
  have p1 : IsProbabilityMeasure P1 := (Measure.isProbabilityMeasure_map_iff rm.aemeasurable).2 inferInstance
  have prob : ∀ (b : Fin K → ℝ≥0) (q : ℝ) m, 0 ≤ q → q ≤ 1 → IsProbabilityMeasure (outcome b q m) := fun b q m h0 h1 =>
    ⟨by
      simp only [outcome, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
        Measure.map_apply (by fun_prop : Measurable fun ζ : Fin K → ℝ => (true, m + ζ)) MeasurableSet.univ,
        Set.preimage_univ]
      rw [← ENNReal.ofReal_add h0 (by linarith)]; simp⟩
  have pR := prob (fun _ => 161 / 160) (1 / 2) 0 (by norm_num) (by norm_num)
  have mk : Measurable (Prod.mk () : (Fin J → Bool × (Fin K → ℝ)) → _) := by fun_prop
  refine ⟨Measure.pi fun _ => P1, (Measure.pi fun _ => outcome (fun _ => 161 / 160) (1 / 2) 0).map (Prod.mk ()),
    inferInstance, (Measure.isProbabilityMeasure_map_iff mk.aemeasurable).2 inferInstance, fun j => ?_, fun r j => ?_, fun r j ν hν => ?_,
    fun ν hν S hS => ?_⟩
  · simp only [fineEngine_nonce]
    have p0 : ∀ p : Fin K → Pat, 0 ≤ relSq (fun _ => 1) fun i => real (p i) :=
      fun p => Finset.sum_nonneg fun i _ => by positivity
    rw [integral_comp_eval (μ := fun _ : Fin J => P1) (i := j) (f := fun p => relSq (fun _ => 1) fun i => real (p i))
      Measurable.of_discrete.aestronglyMeasurable, ← ENNReal.ofReal_le_ofReal_iff (integral_nonneg p0),
      ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ p0), hP1,
      lintegral_map Measurable.of_discrete rm]
    exact mean_fine hK'
  · rw [fineEngine_nonce]; exact relSq_real hK' _
  · rw [fineEngine_nonce]; exact test_fine hK' hν _
  · set κ : Fin J → (Fin K → Pat) → Measure (Bool × (Fin K → ℝ)) :=
      fun j p => attempt (fun _ => 1) (fun _ => 1 / 160) (1 / 2) (fun i => real (p i)) (ν j) with hκ
    have pκ : ∀ j p, IsProbabilityMeasure (κ j p) := fun j p => prob _ _ _ (by positivity) (test_fine hK' (hν j) p)
    have pb : ∀ j, IsProbabilityMeasure (P1.bind (κ j)) := fun j => ⟨by
      rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]; simp⟩
    have e : viewDist (Measure.pi fun _ => P1) (fineEngine J K).shown (fineEngine J K).attemptNonce (fun _ => 1)
        (fun _ => 1 / 160) (1 / 2) ν S = (Measure.pi fun j => P1.bind (κ j)) (Prod.mk () ⁻¹' S) := by
      rw [← bind_pi, viewDist, Measure.bind_apply hS Measurable.of_discrete.aemeasurable,
        Measure.bind_apply (mk hS) Measurable.of_discrete.aemeasurable]
      refine lintegral_congr fun r => ?_
      simp only [fineEngine_nonce]
      exact Measure.map_apply mk hS
    choose lam l1 l2 l3 using fun j => common_part hK' (hν j)
    have := pi_close lam (fun j => P1.bind (κ j)) (fun _ => outcome (fun _ => 161 / 160) (1 / 2) 0)
      (fun j => Measure.le_iff.mpr fun s hs => by
        rw [Measure.bind_apply hs Measurable.of_discrete.aemeasurable, hP1, lintegral_map Measurable.of_discrete rm]
        exact l1 j s hs) l2 (by norm_num) l3 (mk hS)
    rw [Real.rpow_one, one_mul, measureReal_def, e, measureReal_def, Measure.map_apply mk hS]
    refine this.trans (add_le_add le_rfl ?_)
    rw [Fintype.card_fin, hJ]
    norm_num

/-- The price applies to this engine, and asks for 3.66 squares a shown coordinate of a pass at the ratio 160. It spends 400. -/
theorem priced {J : ℕ} (hJ : J = 2 ^ 60) :
    (J : ℝ) * (1 / 2) * 2816 * (Real.logb 2 (1 + (160 : ℝ≥0)) / 2 - 0.002) ≤ (J * 2816 * 200 : ℕ) := by
  obtain ⟨P, Ω, _, _, h1, h2, h3, h4⟩ := meets hJ (K := 2816) rfl
  exact price ℚ _ _ _ J _ (fineEngine J 2816) P 1 160 (1 / 2) (1 / 2 ^ 22) 16384 one_pos (by norm_num) (by norm_num)
    (by rw [hJ]; norm_num) (by rw [hJ]; norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) h1 h2 h3 Ω
    (Or.inr ⟨1, 1, 1 / 2 ^ 100, zero_le_one, one_pos, le_rfl, by norm_num, by positivity, le_rfl, h4⟩)

end LowerBounds.Squares.Witness.Ratio

end
