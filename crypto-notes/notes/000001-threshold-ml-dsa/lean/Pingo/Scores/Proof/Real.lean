import Pingo.Scores.Proof.Attempt
import Glaze.Proof.Release

/-! # Nonces with real coefficients -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Real Finset Glaze JointTest JointTest.Proof
open Pingo.Coin Pingo.Coin.Proof
open Common hiding Vec
open scoped ENNReal
variable {d m h : ℕ}

theorem lintegral_exp_gauss {v : ℝ} (hv : 0 ≤ v) : ∫⁻ s, .ofReal (exp s) ∂gaussianReal (-v / 2) v.toNNReal = 1 := by
  have i := integrable_exp_mul_gaussianReal (μ := -v / 2) (v := v.toNNReal) 1
  have e := congrFun (mgf_id_gaussianReal (μ := -v / 2) (v := v.toNNReal)) 1
  simp only [mgf, id, one_mul, Real.coe_toNNReal _ hv] at i e
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => (exp_pos _).le), e,
    show -v / 2 * 1 + v * 1 ^ 2 / 2 = 0 by ring, exp_zero, ENNReal.ofReal_one]

/-- The private draws of one signer: latent, noise and the coins of the rounding. -/
abbrev Own (d m : ℕ) := Vec (m + 1) × Vec d × (ℝ × ℝ) × ℝ
/-- Their distribution. -/
def own (P : Party d m) : Measure (Own d m) := (stdGaussian (Vec (m + 1))).prod ((multivariateGaussian 0 (noise P)).prod coins)
instance (P : Party d m) : IsProbabilityMeasure (own P) := by unfold own; infer_instance
/-- The score and the nonce that they give. -/
def ownScore (P : Party d m) (x : Own d m) : ℤ := score (P.padded x.1) x.2.2
def ownNonce (P : Party d m) (x : Own d m) : Vec d := P.nonce x.1 x.2.1

theorem measurable_ownScore (P : Party d m) : Measurable (ownScore P) :=
  measurable_score.comp (((measurable_padded P).comp measurable_fst).prodMk measurable_snd.snd)
theorem measurable_ownNonce (P : Party d m) : Measurable (ownNonce P) :=
  (Glaze.Proof.measurable_nonce P).comp (f := fun x : Own d m => (x.1, x.2.1)) (measurable_fst.prodMk measurable_snd.fst)
theorem measurable_weight (P : Party d m) : Measurable fun x => exp (delta * ownScore P x) :=
  (Measurable.of_discrete (f := fun n : ℤ => exp (delta * n))).comp (measurable_ownScore P)

theorem own_tilt (P : Party d m) (ok : P.Ok) :
    ((own P).withDensity fun x => .ofReal (exp (delta * ownScore P x))).map (ownNonce P) =
      multivariateGaussian (-P.shift) P.cov := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have mw := (measurable_weight P).ennreal_ofReal
  have mF : Measurable fun x => F (ownNonce P x) := hF.comp (measurable_ownNonce P)
  have mθ : Measurable fun y : Vec d => ENNReal.ofReal (exp (P.trueScore y)) :=
    (Glaze.Proof.measurable_trueScore P).exp.ennreal_ofReal
  have mG : Measurable fun p : Vec d × ℝ => ENNReal.ofReal (exp (P.trueScore p.1)) * F p.1 * .ofReal (exp p.2) :=
    ((mθ.mul hF).comp measurable_fst).mul measurable_snd.exp.ennreal_ofReal
  have a := (Glaze.Proof.latent_pair P ok).1.lintegral_comp mG
  rw [lintegral_prod_mul (f := fun y => ENNReal.ofReal (exp (P.trueScore y)) * F y) (g := fun s => ENNReal.ofReal (exp s))
    (mθ.mul hF).aemeasurable measurable_exp.ennreal_ofReal.aemeasurable, lintegral_exp_gauss (gap_nonneg P ok), mul_one] at a
  replace a := (lintegral_prod _ (mG.comp (Glaze.Proof.latent_pair P ok).1.measurable).aemeasurable).symm.trans a
  rw [lintegral_map hF (measurable_ownNonce P), lintegral_withDensity_eq_lintegral_mul _ mw mF, ← Glaze.Proof.gauss_tilt P ok,
    lintegral_withDensity_eq_lintegral_mul _ mθ hF, own, lintegral_prod _ (mw.mul mF).aemeasurable]
  refine Eq.trans (lintegral_congr fun g => ?_) a
  refine (lintegral_prod _ ((mw.mul mF).comp measurable_prodMk_left).aemeasurable).trans (lintegral_congr fun n => ?_)
  have e := lintegral_mul_const (μ := coins) (F (P.nonce g n))
    (f := fun c => ENNReal.ofReal (exp (delta * score (P.padded g) c)))
    ((Measurable.of_discrete (f := fun n : ℤ => ENNReal.ofReal (exp (delta * n)))).comp (measurable_score_right _))
  refine e.trans ?_
  simp only [Function.comp]
  rw [lintegral_score, mul_right_comm, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, add_sub_cancel]

theorem realNonce : RealNonce := fun _ _ P ok => own_tilt P ok

theorem mix_own (P : Party d m) (hk : ‖P.kc‖ ≤ P.len) : mix (own P) (fun x => pure (ownScore P x)) = pi1 P.len := by
  ext n
  have mp := measurable_pure (measurable_ownScore P) n
  rw [mix_apply _ (measurable_pure (measurable_ownScore P)), pi1_eq P hk, own, lintegral_prod _ mp.aemeasurable]
  refine lintegral_congr fun g => ?_
  rw [scoreLaw_apply]
  exact (lintegral_prod _ (mp.comp measurable_prodMk_left).aemeasurable).trans
    ((lintegral_const (∫⁻ x, (pure (score (P.padded g) x) : PMF ℤ) n ∂coins)).trans (by rw [measure_univ, mul_one]))

section All
variable {B : ℝ} {P : Fin h → Party d m}

/-- The sum of the scores, and the nonces. -/
def allScore (P : Fin h → Party d m) (w : Fin h → Own d m) : ℤ := ∑ i, ownScore (P i) (w i)
def allNonce (P : Fin h → Party d m) (w : Fin h → Own d m) : Fin h → Vec d := fun i => ownNonce (P i) (w i)

theorem measurable_allScore : Measurable (allScore P) :=
  Finset.measurable_sum _ fun i _ => (measurable_ownScore _).comp (measurable_pi_apply i)
theorem measurable_allNonce : Measurable (allNonce P) :=
  Measurable.of_eval fun i => (measurable_ownNonce _).comp (measurable_pi_apply i)

theorem lintegral_allScore (hP : ∀ i, (P i).len = B ∧ (P i).Ok) (g : ℤ → ℝ≥0∞) :
    ∫⁻ w, g (allScore P w) ∂Measure.pi (fun i => own (P i)) = mean (honestTotal (Fin h) B) g := by
  have e : (fun _ : Fin h => pi1 B) = fun i => mix (own (P i)) fun x => pure (ownScore (P i) x) :=
    funext fun i => by rw [mix_own _ (hP i).2.2.2.1, (hP i).1]
  rw [honestTotal, mean_map, e, indep_mix _ fun i => measurable_pure (measurable_ownScore (P i)),
    mean_mix _ (measurable_indep fun i => measurable_pure (measurable_ownScore (P i)))]
  simp only [indep_pure, mean_pure']; rfl

theorem all_tilt (hP : ∀ i, (P i).len = B ∧ (P i).Ok) :
    ((Measure.pi fun i => own (P i)).withDensity fun w => .ofReal (∏ i, exp (delta * ownScore (P i) (w i)))).map (allNonce P) =
      ideal P := by
  have one : ∀ i, IsProbabilityMeasure ((own (P i)).withDensity fun x => .ofReal (exp (delta * ownScore (P i) x))) := fun i =>
    ⟨by rw [← Set.preimage_univ (f := ownNonce (P i)), ← Measure.map_apply (measurable_ownNonce _) MeasurableSet.univ,
      own_tilt _ (hP i).2, measure_univ]⟩
  rw [← Glaze.Proof.pi_withDensity _ (fun i x => exp (delta * ownScore (P i) x)) (fun i => measurable_weight _)
    (fun _ _ => (exp_pos _).le) fun i => ?_]
  · refine (Measure.pi_map_pi fun i => (measurable_ownNonce (P i)).aemeasurable).trans ?_
    simp only [own_tilt _ (hP _).2]; rfl
  · refine ⟨(measurable_weight _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ => (exp_pos _).le), ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, measure_univ]
    exact ENNReal.one_lt_top

/-- The measure of the nonces at `v_H = v`. -/
def slice (P : Fin h → Party d m) (v : ℤ) : Measure (Fin h → Vec d) :=
  ((Measure.pi fun i => own (P i)).withDensity fun w => coinInf (v - allScore P w)).map (allNonce P)

theorem measurable_coin (v : ℤ) : Measurable fun w => coinInf (v - allScore P w) :=
  (Measurable.of_discrete (f := fun n => coinInf (v - n))).comp measurable_allScore

theorem slice_mem (hP : ∀ i, (P i).len = B ∧ (P i).Ok) (v : ℤ) :
    ENNReal.ofReal ((1 - eps) * geometric v) • ideal P ≤ slice P v ∧
      slice P v ≤ ENNReal.ofReal ((1 + eps) * geometric v) • ideal P := by
  have mw : Measurable fun w : Fin h → Own d m => ENNReal.ofReal (∏ i, exp (delta * ownScore (P i) (w i))) :=
    (Finset.measurable_prod _ fun i _ => (measurable_weight _).comp (measurable_pi_apply i)).ennreal_ofReal
  have key : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal (a * geometric v) • ideal P = ((Measure.pi fun i => own (P i)).withDensity
      fun w => .ofReal (a * geometric (v - allScore P w))).map (allNonce P) := fun a ha => by
    rw [← all_tilt hP, ← Measure.map_smul _ measurable_allNonce.aemeasurable, ← withDensity_smul _ mw]
    congr 2; funext w
    rw [allScore, geometric_sub, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ha (geometric_pos v).le)]; rfl
  rw [key _ (by linarith [eps_lt_one]), key _ (by linarith [eps_pos])]
  exact ⟨Measure.map_mono (withDensity_mono (.of_forall fun w => (within_coinInf _).1)) measurable_allNonce,
    Measure.map_mono (withDensity_mono (.of_forall fun w => (within_coinInf _).2)) measurable_allNonce⟩

theorem lintegral_realJoint {F : (Fin h → Vec d) × ℤ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂realJoint P = ∑' v, ∫⁻ y, F (y, v) ∂slice P v := by
  have mj : Measurable fun x : ℤ × (Fin h → Own d m) => (allNonce P x.2, x.1 + allScore P x.2) :=
    (measurable_allNonce.comp measurable_snd).prodMk (measurable_fst.add (measurable_allScore.comp measurable_snd))
  have mv : ∀ v, Measurable fun w => F (allNonce P w, v) := fun v => hF.comp (measurable_allNonce.prodMk measurable_const)
  have e : realJoint P = ((Measure.count.withDensity coinInf).prod (Measure.pi fun i => own (P i))).map
    fun x => (allNonce P x.2, x.1 + allScore P x.2) := rfl
  rw [e, lintegral_map hF mj]
  refine (lintegral_prod_symm _ (hF.comp mj).aemeasurable).trans ?_
  simp only [slice]
  have s : ∀ v, ∫⁻ y, F (y, v) ∂((Measure.pi fun i => own (P i)).withDensity fun w => coinInf (v - allScore P w)).map (allNonce P) =
      ∫⁻ w, coinInf (v - allScore P w) * F (allNonce P w, v) ∂Measure.pi fun i => own (P i) := fun v => by
    rw [lintegral_map (f := fun y => F (y, v)) (hF.comp measurable_prodMk_right) measurable_allNonce,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_coin v) (mv v)]; rfl
  simp only [s]
  rw [← lintegral_tsum fun v => ((measurable_coin v).fun_mul (mv v)).aemeasurable]
  refine lintegral_congr fun w => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ Measurable.of_discrete Measurable.of_discrete, lintegral_count,
    ← (Equiv.subRight (allScore P w)).tsum_eq]
  simp only [Pi.mul_apply, Equiv.subRight_apply, Function.comp, sub_add_cancel]
end All

/-- A measure between two multiples of a probability has a density between the two factors, at each point. -/
theorem exists_density {Y : Type} [MeasurableSpace Y] {Q ν : Measure Y} [IsProbabilityMeasure Q] {a ε : ℝ} (ha : 0 < a)
    (e0 : 0 ≤ ε) (e1 : ε < 1) (lo : ENNReal.ofReal ((1 - ε) * a) • Q ≤ ν) (hi : ν ≤ ENNReal.ofReal ((1 + ε) * a) • Q) :
    ∃ u : Y → ℝ, Measurable u ∧ (∀ y, |u y - 1| ≤ ε) ∧ ν = Q.withDensity fun y => .ofReal (a * u y) := by
  haveI : IsFiniteMeasure ν := ⟨(hi Set.univ).trans_lt (by simp)⟩
  have ac : ν ≪ Q := Measure.absolutelyContinuous_of_le_smul hi
  have b0 : (fun _ => ENNReal.ofReal ((1 - ε) * a)) ≤ᵐ[Q] ν.rnDeriv Q :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun s _ _ => by
      rw [Measure.setLIntegral_rnDeriv ac, setLIntegral_const]; exact lo s
  have b1 : ν.rnDeriv Q ≤ᵐ[Q] fun _ => ENNReal.ofReal ((1 + ε) * a) :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _) fun s _ _ => by
      rw [Measure.setLIntegral_rnDeriv ac, setLIntegral_const]; exact hi s
  refine ⟨fun y => max (1 - ε) (min (1 + ε) ((ν.rnDeriv Q y).toReal / a)), measurable_const.max (measurable_const.min
    ((Measure.measurable_rnDeriv _ _).ennreal_toReal.div_const _)), fun y => abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · linarith [le_max_left (1 - ε) (min (1 + ε) ((ν.rnDeriv Q y).toReal / a))]
  · linarith [max_le (show 1 - ε ≤ 1 + ε by linarith) (min_le_left (1 + ε) ((ν.rnDeriv Q y).toReal / a))]
  · refine (Measure.withDensity_rnDeriv_eq _ _ ac).symm.trans (withDensity_congr_ae ?_)
    filter_upwards [b0, b1] with y h0 h1
    have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have c0 := (le_div_iff₀ ha).2 ((ENNReal.ofReal_le_iff_le_toReal fin).1 h0)
    have c1 := (div_le_iff₀ ha).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) h1)
    rw [min_eq_right c1, max_eq_right c0, mul_div_cancel₀ _ ha.ne', ENNReal.ofReal_toReal fin]

theorem realRelease : RealRelease := by
  intro d m h B P hP
  haveI : IsProbabilityMeasure (ideal P) := by unfold ideal; infer_instance
  have ep := eps_pos; have e1 := eps_lt_one
  have e2 : eps ≤ 1 / 10 ^ 4 := eps_mem.2.trans (by norm_num)
  choose u mu bu hu using fun v => exists_density (geometric_pos v) ep.le e1 (slice_mem hP v).1 (slice_mem hP v).2
  set M : ℤ → ℝ := fun v => ∫ y, u v y ∂ideal P with hM
  have M1 : ∀ v, |M v - 1| ≤ eps := fun v => (Glaze.Proof.near_of_bound (ideal P) (mu v) e1 (bu v)).1
  have M0 : ∀ v, 0 < M v := fun v => by linarith [(abs_le.1 (M1 v)).1]
  have u0 : ∀ v y, 0 ≤ u v y := fun v y => by linarith [(abs_le.1 (bu v y)).1]
  have top : ∀ v, upsilonInf (honestTotal (Fin h) B) v = .ofReal (geometric v * M v) := fun v => by
    have a : slice P v Set.univ = upsilonInf (honestTotal (Fin h) B) v := by
      rw [slice, Measure.map_apply measurable_allNonce MeasurableSet.univ, Set.preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_allScore hP fun n => coinInf (v - n)]; rfl
    have i : Integrable (u v) (ideal P) := Integrable.of_bound (mu v).aestronglyMeasurable 2 (.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (u0 v y)]; linarith [(abs_le.1 (bu v y)).2])
    rw [← a, hu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal
      (i.const_mul _) (.of_forall fun y => mul_nonneg (geometric_pos v).le (u0 v y)), integral_const_mul]
  have mΞ : Measurable fun x : (Fin h → Vec d) × ℤ => u x.2 x.1 / M x.2 :=
    measurable_from_prod_countable_left fun v => (mu v).div_const (M v)
  have near : ∀ v, NearOne (ideal P) (fun y => u v y / M v) eps := fun v => by
    simpa only [add_sub_cancel, add_zero, mul_one] using Glaze.Proof.ratio _ (ideal P) (fun y => u v y - 1) (fun _ => 0) eps
      ((mu v).sub_const 1) measurable_const e2 (bu v) fun _ => by rw [abs_zero]; positivity
  refine ⟨_, mΞ, Measure.ext_of_lintegral _ fun F hF => ?_, fun v => ⟨?_, near v, fun α a2 a28 => ?_⟩⟩
  · have md : Measurable fun x : (Fin h → Vec d) × ℤ => upsilonInf (honestTotal (Fin h) B) x.2 * .ofReal (u x.2 x.1 / M x.2) :=
      ((Measurable.of_discrete (f := upsilonInf (honestTotal (Fin h) B))).comp measurable_snd).mul mΞ.ennreal_ofReal
    rw [lintegral_realJoint hF, lintegral_withDensity_eq_lintegral_mul _ md hF, lintegral_prod_symm _ (md.mul hF).aemeasurable,
      lintegral_count]
    refine tsum_congr fun v => ?_
    rw [hu, lintegral_withDensity_eq_lintegral_mul _ ((mu v).const_mul _).ennreal_ofReal (g := fun y => F (y, v))
      (hF.comp measurable_prodMk_right)]
    refine lintegral_congr fun y => ?_
    simp only [Pi.mul_apply]
    rw [top, ← ENNReal.ofReal_mul (mul_pos (geometric_pos v) (M0 v)).le, mul_assoc, mul_div_cancel₀ _ (M0 v).ne']
  · have g := geometric_pos v; have b := abs_le.1 (M1 v)
    rw [top]
    exact ⟨ENNReal.ofReal_le_ofReal (by nlinarith [b.1]), ENNReal.ofReal_le_ofReal (by nlinarith [b.2])⟩
  · have := Glaze.Proof.moment _ (ideal P) (fun y => u v y / M v) (fun _ => 0) α eps 0 ((mu v).div_const _) measurable_const
      a2 a28 ep.le (rpow_le_rpow_of_exponent_le one_le_two (by norm_num)) (by norm_num) (near v) (by simp) (by simp)
    simp only [add_zero, mul_one, releasePrice] at this
    refine this.trans_eq ?_
    congr 1; push_cast; ring

end Pingo.Scores.Proof
