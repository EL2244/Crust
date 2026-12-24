import Glaze.Proof.Tilt
import Glaze.Proof.Ratio
import Glaze.Proof.CombLaw

/-! # Glaze, lemma 5 (c): a pass is a rejection step -/
noncomputable section
namespace Glaze.Proof
open MeasureTheory ProbabilityTheory Real Matrix
open scoped RealInnerProductSpace ENNReal

/-! ## The comb -/

lemma norm_coeff_le {N : ℕ} (table : Fin N → ℝ) (hN : 0 < N) (k : ℤ) : ‖coeff table k‖ ≤ 1 := by
  have h := tableSum_zero_pos table hN
  rw [coeff_eq, norm_div, tableSum_zero, Complex.norm_of_nonneg h.le, div_le_one h]
  exact norm_tableSum_le table _

/-- The bound on the ripple falls as the dither widens. -/
lemma ripple_anti {N : ℕ} (table : Fin N → ℝ) (hN : 0 < N) {D₀ D : ℝ} (h0 : 0 < D₀) (h : D₀ ≤ D) :
    ripple table D ≤ ripple table D₀ := by
  have s : ∀ {E : ℝ}, E ≠ 0 → Summable fun k : ℕ => ‖coeff table (k + 1)‖ * exp (-freq (k + 1) ^ 2 * E ^ 2 / 2) := by
    intro E hE
    have := (summable_dither_weights hE).comp_injective (i := fun k : ℕ => (k : ℤ) + 1) fun a b e => by simpa using e
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) this
    exact mul_le_of_le_one_left (exp_pos _).le (norm_coeff_le table hN _)
  unfold ripple
  refine mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun k => ?_) (s (h0.trans_le h).ne') (s h0.ne')) two_pos.le
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (norm_nonneg _)
  have : D₀ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ h0.le h 2
  nlinarith [sq_nonneg (freq (k + 1))]

lemma measurable_combDensity (N : ℕ) (table : Fin N → ℝ) (D : ℝ) : Measurable (combDensity N table D) := by
  unfold combDensity
  refine Measurable.tsum fun K => Finset.measurable_sum _ fun J _ => Measurable.const_mul ?_ _
  exact (measurable_gaussianPDFReal _ _).comp (measurable_id.sub_const _)

lemma level_pos {N : ℕ} (table : Fin N → ℝ) (hN : 0 < N) : 0 < level table := by
  have := tableSum_zero_pos table hN
  have := log_two_pos'
  unfold level; positivity

/-- The comb's lemma, with a measurable ripple. -/
lemma comb_measurable {N : ℕ} (table : Fin N → ℝ) (hN : 0 < N) {D : ℝ} (hD : D ≠ 0) :
    ∃ e : ℝ → ℝ, Measurable e ∧ ∀ x, combDensity N table D x = level table * exp (-x) * (1 + e x) ∧
      |e x| ≤ ripple table D := by
  obtain ⟨e, he⟩ := comb N table D hN hD
  refine ⟨e, ?_, he⟩
  have hC := level_pos table hN
  have : e = fun x => combDensity N table D x / (level table * exp (-x)) - 1 := funext fun x => by
    rw [(he x).1, mul_div_cancel_left₀ _ (by positivity)]; ring
  rw [this]
  exact ((measurable_combDensity N table D).div (by fun_prop)).sub_const 1

instance (N : ℕ) (table : Fin N → ℝ) : SFinite (tableLaw N table) := by unfold tableLaw; infer_instance

/-! ## One signer -/
section One
variable {d m : ℕ} (P : Party d m) (r : ℝ)

instance : IsProbabilityMeasure (draws P r) := by unfold draws; infer_instance

lemma measurable_nonce : Measurable fun p : Vec (m + 1) × Vec d => P.nonce p.1 p.2 := (nonceL P).continuous.measurable
lemma measurable_padded : Measurable P.padded := by unfold Party.padded; fun_prop

lemma add_dither {a : ℝ} (ha : 0 ≤ a) :
    MeasurePreserving (fun p : ℝ × ℝ => p.1 + p.2) ((gaussianReal (-a / 2) a.toNNReal).prod (dither r))
      (gaussianReal (-(a + r ^ 2) / 2) (a + r ^ 2).toNNReal) := by
  refine ⟨measurable_add, ?_⟩
  have := gaussianReal_conv_gaussianReal (m₁ := -a / 2) (m₂ := -r ^ 2 / 2) (v₁ := a.toNNReal) (v₂ := (r ^ 2).toNNReal)
  rw [Real.toNNReal_add ha (sq_nonneg r), show -(a + r ^ 2) / 2 = -a / 2 + -r ^ 2 / 2 by ring, ← this]
  rfl

lemma latent_pair (h : P.Ok) :
    let pr := (stdGaussian (Vec (m + 1))).prod (multivariateGaussian 0 (P.cov - P.lift * P.liftᵀ))
    MeasurePreserving (fun p => (P.nonce p.1 p.2, P.padded p.1 - P.trueScore (P.nonce p.1 p.2))) pr
      ((multivariateGaussian 0 P.cov).prod (gaussianReal (-P.gap / 2) P.gap.toNNReal)) ∧
    MeasurePreserving (fun p => P.padded p.1) pr (gaussianReal (-P.len ^ 2 / 2) (P.len ^ 2).toNNReal) := by
  intro pr
  have ind : IndepFun Prod.fst Prod.snd pr := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
    simp [pr, Measure.map_fst_prod, Measure.map_snd_prod]
  obtain ⟨h1, h2, h3, h4⟩ := latentLaw d m P _ pr Prod.fst Prod.snd h measurable_fst measurable_snd ind
    (by simp [pr, Measure.map_fst_prod]) (by simp [pr, Measure.map_snd_prod])
  have m1 := measurable_nonce P
  have m2 : Measurable fun p : Vec (m + 1) × Vec d => P.padded p.1 := (measurable_padded P).comp measurable_fst
  have m3 : Measurable fun p : Vec (m + 1) × Vec d => P.padded p.1 - P.trueScore (P.nonce p.1 p.2) :=
    m2.sub ((measurable_trueScore P).comp m1)
  refine ⟨⟨m1.prodMk m3, ?_⟩, ⟨m2, h2⟩⟩
  rw [(indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m3.aemeasurable).1 h3.symm, h1, h4]

/-- The nonce, and the dithered score less the true log-ratio. -/
lemma one_pair (h : P.Ok) (hg : 0 ≤ P.gap) :
    MeasurePreserving (fun w : Vec (m + 1) × Vec d × ℝ =>
        (P.nonce w.1 w.2.1, P.padded w.1 - P.trueScore (P.nonce w.1 w.2.1) + w.2.2)) (draws P r)
      ((multivariateGaussian 0 P.cov).prod (gaussianReal (-(P.gap + r ^ 2) / 2) (P.gap + r ^ 2).toNNReal)) :=
  (((MeasurePreserving.id _).prod (add_dither r hg)).comp (measurePreserving_prodAssoc _ _ _)).comp
    (((latent_pair P h).1.prod (MeasurePreserving.id (dither r))).comp
      ((measurePreserving_prodAssoc _ _ _).symm _))

/-- The dithered score. -/
lemma one_score (h : P.Ok) :
    MeasurePreserving (fun w : Vec (m + 1) × Vec d × ℝ => P.padded w.1 + w.2.2) (draws P r)
      (gaussianReal (-(P.len ^ 2 + r ^ 2) / 2) (P.len ^ 2 + r ^ 2).toNNReal) :=
  (add_dither r (sq_nonneg P.len)).comp (((latent_pair P h).2.prod (MeasurePreserving.id (dither r))).comp
    ((measurePreserving_prodAssoc _ _ _).symm _))
end One

/-! ## All honest signers -/
section All
variable {h d m N : ℕ} (table : Fin N → ℝ) (P : Fin h → Party d m) (r : ℝ)

lemma sum_preserving (v : Fin h → ℝ) (hv : ∀ i, 0 ≤ v i) : MeasurePreserving (fun x : Fin h → ℝ => ∑ i, x i)
    (Measure.pi fun i => gaussianReal (-v i / 2) (v i).toNNReal) (dither √(∑ i, v i)) :=
  ⟨by fun_prop, pi_sum_dither v hv⟩

lemma all_pair (hP : ∀ i, (P i).Ok) (hg : ∀ i, 0 ≤ (P i).gap) :
    MeasurePreserving (fun w : Fin h → Vec (m + 1) × Vec d × ℝ => (fun i => (P i).nonce (w i).1 (w i).2.1,
        ∑ i, ((P i).padded (w i).1 - (P i).trueScore ((P i).nonce (w i).1 (w i).2.1) + (w i).2.2)))
      (Measure.pi fun i => draws (P i) r)
      ((Measure.pi fun i => multivariateGaussian 0 (P i).cov).prod (dither √(∑ i, ((P i).gap + r ^ 2)))) :=
  (((MeasurePreserving.id _).prod (sum_preserving _ fun i => add_nonneg (hg i) (sq_nonneg r))).comp
    (measurePreserving_arrowProdEquivProdArrow _ _ _ _ _)).comp
    (measurePreserving_pi _ _ fun i => one_pair (P i) r (hP i) (hg i))

lemma all_score (hP : ∀ i, (P i).Ok) :
    MeasurePreserving (fun w : Fin h → Vec (m + 1) × Vec d × ℝ => ∑ i, ((P i).padded (w i).1 + (w i).2.2))
      (Measure.pi fun i => draws (P i) r) (dither √(∑ i, ((P i).len ^ 2 + r ^ 2))) :=
  (sum_preserving _ fun i => add_nonneg (sq_nonneg _) (sq_nonneg r)).comp
    (measurePreserving_pi _ _ fun i => one_score (P i) r (hP i))
end All

/-- A value `E + δ` with a density `ρ`, shifted by a function `θ` of an independent `y`. -/
lemma shifted_density {Y : Type} [MeasurableSpace Y] (T ν : Measure ℝ) (μ : Measure Y) [SFinite T] [SFinite ν] [SFinite μ]
    {θ : Y → ℝ} {ρ : ℝ → ℝ≥0∞} (hθ : Measurable θ) (hρ : Measurable ρ) (hc : Measure.conv T ν = volume.withDensity ρ) :
    (T.prod (μ.prod ν)).map (fun p => (p.2.1, p.1 + p.2.2 + θ p.2.1)) =
      (μ.prod volume).withDensity fun p => ρ (p.2 - θ p.1) := by
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  have m1 : Measurable fun p : ℝ × Y × ℝ => (p.2.1, p.1 + p.2.2 + θ p.2.1) := by fun_prop
  have m2 : Measurable fun p : Y × ℝ => ρ (p.2 - θ p.1) := by fun_prop
  have m3 : Measurable fun p : ℝ × Y × ℝ => F (p.2.1, p.1 + p.2.2 + θ p.2.1) := hF.comp m1
  rw [lintegral_map hF m1, lintegral_withDensity_eq_lintegral_mul _ m2 hF, lintegral_prod _ m3.aemeasurable,
    lintegral_prod _ (m2.mul hF).aemeasurable]
  have e1 : ∀ E : ℝ, ∫⁻ q : Y × ℝ, F (q.1, E + q.2 + θ q.1) ∂μ.prod ν = ∫⁻ y, ∫⁻ t, F (y, E + t + θ y) ∂ν ∂μ := fun E =>
    lintegral_prod _ (Measurable.aemeasurable (by fun_prop))
  simp only [e1]
  rw [lintegral_lintegral_swap (Measurable.aemeasurable (Measurable.lintegral_prod_right'
    (f := fun q : (ℝ × Y) × ℝ => F (q.1.2, q.1.1 + q.2 + θ q.1.2)) (by fun_prop)))]
  refine lintegral_congr fun y => ?_
  have m4 : Measurable fun x : ℝ => F (y, x + θ y) := by fun_prop
  rw [← Measure.lintegral_conv m4, hc, lintegral_withDensity_eq_lintegral_mul _ hρ m4,
    ← lintegral_add_right_eq_self (μ := volume) (fun v => ((fun p : Y × ℝ => ρ (p.2 - θ p.1)) * F) (y, v)) (θ y)]
  simp only [Pi.mul_apply, add_sub_cancel_right]

theorem release : Release := by
  intro h d m N table P r D₀ hN ⟨hh, h0, hP⟩
  have ok : ∀ i, (P i).Ok := fun i => (hP i).1
  have hg : ∀ i, D₀ ^ 2 ≤ (P i).gap := fun i => by unfold Party.gap; linarith [(hP i).2]
  have hg0 : ∀ i, 0 ≤ (P i).gap := fun i => (sq_nonneg _).trans (hg i)
  have mj : Measurable fun p : ℝ × (Fin h → Vec (m + 1) × Vec d × ℝ) =>
      (fun i => (P i).nonce (p.2 i).1 (p.2 i).2.1, p.1 + ∑ i, ((P i).padded (p.2 i).1 + (p.2 i).2.2)) :=
    ((all_pair P r ok hg0).measurable.fst.comp measurable_snd).prodMk
      (measurable_fst.add ((all_score P r ok).measurable.comp measurable_snd))
  refine ⟨?_, ?_⟩
  · set D := √(∑ i, ((P i).gap + r ^ 2)) with hD
    have hle : D₀ ≤ D := Real.le_sqrt_of_sq_le <| ((hg ⟨0, hh⟩).trans (le_add_of_nonneg_right (sq_nonneg r))).trans
      (Finset.single_le_sum (f := fun i => (P i).gap + r ^ 2) (fun i _ => add_nonneg (hg0 i) (sq_nonneg r))
        (Finset.mem_univ _))
    have hD0 : D ≠ 0 := (h0.trans_le hle).ne'
    obtain ⟨e, me, he⟩ := comb_measurable table hN hD0
    refine ⟨e, me, fun x => (he x).2.trans (ripple_anti table hN h0 hle), ?_⟩
    set θ : (Fin h → Vec d) → ℝ := fun y => ∑ i, (P i).trueScore (y i) with hθ
    have mθ : Measurable θ := Finset.measurable_sum _ fun i _ => (measurable_trueScore _).comp (measurable_pi_apply i)
    have key := shifted_density (tableLaw N table) (dither D) (Measure.pi fun i => multivariateGaussian 0 (P i).cov) mθ
      (measurable_combDensity N table D).ennreal_ofReal (combLaw N table D hN hD0)
    have pre := (MeasurePreserving.id (tableLaw N table)).prod (all_pair P r ok hg0)
    rw [← hD] at pre
    rw [← pre.map_eq, Measure.map_map (by fun_prop) pre.measurable] at key
    have ej : joint table P r = _ := (congrArg (fun f => Measure.map f _) (funext fun p => ?_)).trans key
    · have mE : Measurable fun y => ENNReal.ofReal (exp (θ y)) := mθ.exp.ennreal_ofReal
      have m1 : Measurable fun p : (Fin h → Vec d) × ℝ => ENNReal.ofReal (exp (θ p.1)) := mE.comp measurable_fst
      have m2 : Measurable fun p : (Fin h → Vec d) × ℝ =>
          ENNReal.ofReal (level table * exp (-p.2) * (1 + e (p.2 - θ p.1))) := by fun_prop
      rw [ej, ← pi_tilt P ok, prod_withDensity_left mE, ← withDensity_mul _ m1 m2]
      congr 1
      funext p
      simp only [Pi.mul_apply, Function.comp]
      rw [(he _).1, ← ENNReal.ofReal_mul (exp_pos _).le, neg_sub, sub_eq_add_neg (θ p.1), Real.exp_add]
      congr 1; ring
    · simp only [Function.comp, Prod.map, id, hθ, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      congr 1; ring
  · have pre := (MeasurePreserving.id (tableLaw N table)).prod (all_score P r ok)
    rw [joint, Measure.map_map measurable_snd mj, Measure.conv, ← pre.map_eq, Measure.map_map measurable_add pre.measurable]
    rfl

theorem oneAttempt : OneAttempt := by
  intro h d m N table P r D₀ ε hN hS hε hε'
  obtain ⟨⟨e, me, he, hj⟩, -⟩ := release h d m N table P r D₀ hN hS
  have hC := level_pos table hN
  have he' : ∀ x, |e x| ≤ ε := fun x => (he x).trans hε
  have h0 : 0 ≤ ε := (abs_nonneg _).trans (he' 0)
  haveI : IsProbabilityMeasure (ideal P) := by unfold ideal; infer_instance
  set θ : (Fin h → Vec d) → ℝ := fun y => ∑ i, (P i).trueScore (y i) with hθ
  have mθ : Measurable θ := Finset.measurable_sum _ fun i _ => (measurable_trueScore _).comp (measurable_pi_apply i)
  set w : (Fin h → Vec d) × ℝ → ℝ := fun p => 1 + e (p.2 - θ p.1) with hw
  have mw : Measurable w := by fun_prop
  set M : ℝ → ℝ := fun v => ∫ y, w (y, v) ∂ideal P with hM
  have mM : Measurable M := mw.stronglyMeasurable.integral_prod_left'.measurable
  have mv : ∀ v, Measurable fun y => w (y, v) := fun v => mw.comp (by fun_prop)
  have hb : ∀ v y, |w (y, v) - 1| ≤ ε := fun v y => by simpa [hw] using he' _
  have hM1 : ∀ v, |M v - 1| ≤ ε := fun v => (near_of_bound (ideal P) (mv v) (by linarith) (hb v)).1
  have hMpos : ∀ v, 0 < M v := fun v => by linarith [(abs_le.1 (hM1 v)).1]
  have hj' : joint table P r = ((ideal P).prod volume).withDensity fun p =>
      ENNReal.ofReal (level table * exp (-p.2) * w p) := hj
  refine ⟨fun v => level table * exp (-v) * M v, fun p => w p / M p.2, by fun_prop, by fun_prop, ?_, ?_, fun v => ⟨?_, ?_⟩⟩
  · rw [hj']
    congr 1
    funext p
    have := (hMpos p.2).ne'
    congr 1; field_simp
  · have mG : Measurable fun p : (Fin h → Vec d) × ℝ => ENNReal.ofReal (level table * exp (-p.2) * w p) := by fun_prop
    refine Measure.ext_of_lintegral _ fun F hF => ?_
    have mF : Measurable fun p : (Fin h → Vec d) × ℝ => F p.2 := hF.comp measurable_snd
    rw [hj', lintegral_map hF measurable_snd, lintegral_withDensity_eq_lintegral_mul _ mG mF,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hF, lintegral_prod_symm _ (mG.mul mF).aemeasurable]
    refine lintegral_congr fun v => ?_
    simp only [Pi.mul_apply]
    have iw : Integrable (fun y => w (y, v)) (ideal P) :=
      Integrable.of_bound (mv v).aestronglyMeasurable (1 + ε) (.of_forall fun y => by
        have := abs_le.1 (hb v y); rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
    rw [lintegral_mul_const _ (by fun_prop), ← ofReal_integral_eq_lintegral_ofReal (iw.const_mul _)
      (.of_forall fun y => mul_nonneg (by positivity) (by linarith [(abs_le.1 (hb v y)).1])), integral_const_mul]
  · have hp : 0 < level table * exp (-v) := by positivity
    rw [← mul_sub_one, abs_mul, abs_of_pos hp, mul_comm ε]
    exact mul_le_mul_of_nonneg_left (hM1 v) hp.le
  · have := ratio _ (ideal P) (fun y => e (v - θ y)) (fun _ => 0) ε (by fun_prop) measurable_const hε' (fun _ => he' _)
      fun _ => by simp; positivity
    simpa [hw, hM] using this

end Glaze.Proof
