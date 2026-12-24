import LowerBounds.Reject.AnyLaw.Statement
import LowerBounds.Reject.Gauss.Proof.Step
/-! # Weights and the envelope

A mean against a weighted mean, the weight on the lowest values, coins, and products of weights. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw
open MeasureTheory ProbabilityTheory Real Function Filter Topology
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

variable {Z U : Type} [MeasurableSpace Z] [MeasurableSpace U]

theorem Weight.le_height {μ : Measure U} {δ : ℝ} {w : U → ℝ≥0} (h : Weight μ δ w) (u : U) :
    (w u : ℝ≥0∞) ≤ ENNReal.ofReal (1 / δ) := by
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (h.2.1 u)

theorem envelope_le {μ : Measure U} {δ : ℝ} {w : U → ℝ≥0} (h : Weight μ δ w) (F : U → ℝ≥0) :
    envelope μ δ F ≤ ∫⁻ u, w u * F u ∂μ := iInf₂_le w h

theorem root_le (a b : ℝ≥0) :
    (a : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ (b : ℝ≥0∞) ^ (1 / 2 : ℝ) + ENNReal.ofReal (hell a b) ^ (1 / 2 : ℝ) := by
  have e : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r ^ (1 / 2 : ℝ) = ENNReal.ofReal √r := fun r hr => by
    rw [ENNReal.ofReal_rpow_of_nonneg hr (by norm_num), sqrt_eq_rpow]
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := b), e _ a.coe_nonneg, e _ b.coe_nonneg, hell, e _ (sq_nonneg _),
    ← ENNReal.ofReal_add (sqrt_nonneg _) (sqrt_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [sqrt_sq_eq_abs]
  linarith [le_abs_self (√(a : ℝ) - √(b : ℝ))]

theorem weightedMean_holds : WeightedMean := by
  intro U _ μ _ F w G δ x hF hδ hw hx hx1
  have hx' : 0 < 1 - x := sub_pos.2 hx1
  have hW : Measurable fun u => (w u : ℝ≥0∞) := hw.1.coe_nnreal_ennreal
  have hF' : Measurable fun u => (F u : ℝ≥0∞) := hF.coe_nnreal_ennreal
  have h2 : ∫⁻ u, (w u : ℝ≥0∞) ^ 2 ∂μ ≤ ENNReal.ofReal ((1 / √δ) ^ 2) := by
    rw [div_pow, one_pow, sq_sqrt hδ.le, ← mul_one (ENNReal.ofReal _), ← hw.2.2, ← lintegral_const_mul _ hW]
    exact lintegral_mono fun u => by rw [sq]; exact mul_le_mul_left (hw.le_height u) _
  have h := Gauss.point μ hF' (Gauss.measurable_hell hF.coe_nnreal_real (measurable_const (a := (G : ℝ)))) hW G
    (S := 1 / √δ) (η := x / (1 - x)) (by positivity) (by positivity) hw.2.2 h2 (fun u => root_le _ _)
    (fun u => by rw [Gauss.hell_comm]; exact root_le _ _)
  rw [show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring,
    show (1 + 1 / (x / (1 - x))) * (1 + 1 / √δ) ^ 2 = (1 + 1 / √δ) ^ 2 / x by field_simp; ring] at h
  refine h.trans (add_le_add_left (mul_le_mul_right ?_ _) _)
  have cs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) Real.HolderConjugate.two_two
    (f := fun u => (w u : ℝ≥0∞) ^ (1 / 2 : ℝ)) (g := fun u => ((w u : ℝ≥0∞) * F u) ^ (1 / 2 : ℝ))
    (hW.pow_const _).aemeasurable ((hW.mul hF').pow_const _).aemeasurable
  simp only [Pi.mul_apply, Gauss.rpow_half_sq, hw.2.2, ENNReal.one_rpow, one_mul] at cs
  rw [← Gauss.rpow_half_sq (∫⁻ u, (w u : ℝ≥0∞) * F u ∂μ)]
  refine ENNReal.rpow_le_rpow (le_trans (lintegral_mono fun u => le_of_eq ?_) cs) (by norm_num)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

/-- A weight that is full below a level and 0 above it gives the least mean. -/
theorem envelope_eq {μ : Measure U} {δ : ℝ} {F w : U → ℝ≥0} (hF : Measurable F) (hw : Weight μ δ w) {q : ℝ≥0∞}
    (hq : ∀ u, (F u < q → (w u : ℝ) = 1 / δ) ∧ (q < F u → w u = 0)) :
    envelope μ δ F = ∫⁻ u, w u * F u ∂μ := by
  refine le_antisymm (envelope_le hw F) (le_iInf₂ fun v hv => ?_)
  have hW : Measurable fun u => (w u : ℝ≥0∞) := hw.1.coe_nnreal_ennreal
  have hV : Measurable fun u => (v u : ℝ≥0∞) := hv.1.coe_nnreal_ennreal
  have hF' : Measurable fun u => (F u : ℝ≥0∞) := hF.coe_nnreal_ennreal
  have low : ∀ u, F u < q → v u ≤ w u := fun u h => by
    rw [← NNReal.coe_le_coe, (hq u).1 h]; exact hv.2.1 u
  rcases eq_or_ne q ∞ with rfl | hq'
  · have e : (fun u => (v u : ℝ≥0∞)) =ᵐ[μ] fun u => w u :=
      ae_eq_of_ae_le_of_lintegral_le (ae_of_all _ fun u => ENNReal.coe_le_coe.2 (low u ENNReal.coe_lt_top))
        (by rw [hv.2.2]; exact ENNReal.one_ne_top) hW.aemeasurable (by rw [hv.2.2, hw.2.2])
    exact le_of_eq (lintegral_congr_ae (e.mono fun u hu => by simp only [hu]))
  lift q to ℝ≥0 using hq'
  have pt : ∀ u, (w u : ℝ≥0∞) * F u + v u * q ≤ v u * F u + w u * q := fun u => by
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    rcases lt_trichotomy (F u) q with h | h | h
    · have h1 : (v u : ℝ) ≤ w u := low u (ENNReal.coe_lt_coe.2 h)
      have h2 : (F u : ℝ) < q := h
      nlinarith
    · rw [h]; linarith
    · have h2 : (q : ℝ) < F u := h
      rw [(hq u).2 (ENNReal.coe_lt_coe.2 h)]
      have := (v u).2
      simp only [NNReal.coe_zero, NNReal.val_eq_coe] at *
      nlinarith
  have h := lintegral_mono (μ := μ) pt
  rw [lintegral_add_left (hW.fun_mul hF'), lintegral_add_left (hV.fun_mul hF'), lintegral_mul_const _ hV,
    lintegral_mul_const _ hW, hv.2.2, hw.2.2, one_mul] at h
  exact ENNReal.le_of_add_le_add_right ENNReal.coe_ne_top h

/-- The level below which a fraction `δ` of the values lies. -/
def level (μ : Measure U) (δ : ℝ) (F : U → ℝ≥0) : ℝ≥0∞ := sInf {t | ENNReal.ofReal δ ≤ μ {u | (F u : ℝ≥0∞) ≤ t}}

variable {μ : Measure U} [IsProbabilityMeasure μ] {δ : ℝ}

theorem le_at_level {F : U → ℝ≥0} (hF : Measurable F) (h1 : δ ≤ 1) :
    ENNReal.ofReal δ ≤ μ {u | (F u : ℝ≥0∞) ≤ level μ δ F} := by
  rcases eq_or_ne (level μ δ F) ∞ with h | h
  · simpa [h] using h1
  obtain ⟨s, hs, hm, ht⟩ := exists_seq_strictAnti_tendsto' (lt_top_iff_ne_top.2 h)
  have e : {u | (F u : ℝ≥0∞) ≤ level μ δ F} = ⋂ n, {u | (F u : ℝ≥0∞) ≤ s n} := by
    ext u
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h n => h.trans (hm n).1.le, fun h => ge_of_tendsto' ht h⟩
  have an : Antitone fun n => {u | (F u : ℝ≥0∞) ≤ s n} := fun a b hab u (hu : _ ≤ _) => le_trans hu (hs.antitone hab)
  rw [e, an.measure_iInter
    (fun n => (measurableSet_le hF.coe_nnreal_ennreal measurable_const).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  refine le_iInf fun n => ?_
  obtain ⟨t, h1, h2⟩ := sInf_lt_iff.1 (hm n).1
  exact le_trans h1 (measure_mono fun u (hu : _ ≤ _) => (le_trans hu h2.le : _ ≤ _))

omit [IsProbabilityMeasure μ] in
theorem below_level (F : U → ℝ≥0) : μ {u | (F u : ℝ≥0∞) < level μ δ F} ≤ ENNReal.ofReal δ := by
  rcases eq_or_ne (level μ δ F) 0 with h | h
  · simp [h]
  obtain ⟨s, hs, hm, ht⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 h)
  have e : {u | (F u : ℝ≥0∞) < level μ δ F} = ⋃ n, {u | (F u : ℝ≥0∞) ≤ s n} := by
    ext u
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h => ((ht.eventually (lt_mem_nhds h)).exists).imp fun n hn => hn.le, fun ⟨n, h⟩ => h.trans_lt (hm n).2⟩
  have mo : Monotone fun n => {u | (F u : ℝ≥0∞) ≤ s n} := fun a b hab u (hu : _ ≤ _) => le_trans hu (hs.monotone hab)
  rw [e, mo.measure_iUnion]
  exact iSup_le fun n => le_of_not_ge fun h => (hm n).2.not_ge (sInf_le h)

theorem measurable_level {F : Z → U → ℝ≥0} (hF : Measurable (uncurry F)) (h1 : δ ≤ 1) :
    Measurable fun z => level μ δ (F z) := by
  refine measurable_of_Iic fun t => ?_
  have e : (fun z => level μ δ (F z)) ⁻¹' Set.Iic t = {z | ENNReal.ofReal δ ≤ μ {u | (F z u : ℝ≥0∞) ≤ t}} := by
    ext z
    refine ⟨fun (h : level μ δ (F z) ≤ t) => (le_at_level (μ := μ) hF.of_uncurry_left h1).trans
      (measure_mono fun u (hu : _ ≤ _) => (le_trans hu h : _ ≤ _)), fun h => ?_⟩
    exact (sInf_le (s := {t | ENNReal.ofReal δ ≤ μ {u | (F z u : ℝ≥0∞) ≤ t}}) h :)
  rw [e]
  exact measurableSet_le measurable_const
    (measurable_measure_prodMk_left (measurableSet_le hF.coe_nnreal_ennreal measurable_const))

/-- The weight on values that equal the level. -/
def tie (μ : Measure U) (δ : ℝ) (F : U → ℝ≥0) : ℝ≥0∞ :=
  (1 - ENNReal.ofReal (1 / δ) * μ {u | (F u : ℝ≥0∞) < level μ δ F}) / μ {u | (F u : ℝ≥0∞) = level μ δ F}

/-- The weight on the lowest values. -/
def lowest (μ : Measure U) (δ : ℝ) (F : U → ℝ≥0) (u : U) : ℝ≥0∞ :=
  if F u < level μ δ F then ENNReal.ofReal (1 / δ) else if F u = level μ δ F then tie μ δ F else 0

theorem height_mul (h0 : 0 < δ) : ENNReal.ofReal (1 / δ) * ENNReal.ofReal δ = 1 := by
  rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel h0.ne', ENNReal.ofReal_one]

theorem rest_le {F : U → ℝ≥0} (hF : Measurable F) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    1 - ENNReal.ofReal (1 / δ) * μ {u | (F u : ℝ≥0∞) < level μ δ F} ≤
      ENNReal.ofReal (1 / δ) * μ {u | (F u : ℝ≥0∞) = level μ δ F} := by
  rw [tsub_le_iff_left, ← mul_add, ← height_mul h0]
  refine mul_le_mul_right ((le_at_level (μ := μ) hF h1).trans (le_trans (measure_mono fun u hu => ?_) (measure_union_le _ _))) _
  exact (le_iff_lt_or_eq (a := (F u : ℝ≥0∞))).1 hu

theorem lowest_le {F : U → ℝ≥0} (hF : Measurable F) (h0 : 0 < δ) (h1 : δ ≤ 1) (u : U) :
    lowest μ δ F u ≤ ENNReal.ofReal (1 / δ) := by
  unfold lowest
  split_ifs
  exacts [le_rfl, ENNReal.div_le_of_le_mul (rest_le hF h0 h1), zero_le]

theorem lintegral_lowest {F : U → ℝ≥0} (hF : Measurable F) (h0 : 0 < δ) (h1 : δ ≤ 1) :
    ∫⁻ u, lowest μ δ F u ∂μ = 1 := by
  have hF' : Measurable fun u => (F u : ℝ≥0∞) := hF.coe_nnreal_ennreal
  have mA : MeasurableSet {u | (F u : ℝ≥0∞) < level μ δ F} := measurableSet_lt hF' measurable_const
  have mB : MeasurableSet {u | (F u : ℝ≥0∞) = level μ δ F} := measurableSet_eq_fun hF' measurable_const
  have e : ∀ u, lowest μ δ F u = {u | (F u : ℝ≥0∞) < level μ δ F}.indicator (fun _ => ENNReal.ofReal (1 / δ)) u +
      {u | (F u : ℝ≥0∞) = level μ δ F}.indicator (fun _ => tie μ δ F) u := fun u => by
    unfold lowest
    rcases lt_trichotomy (F u : ℝ≥0∞) (level μ δ F) with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h.not_gt, h.ne']
  simp_rw [e]
  rw [lintegral_add_left (measurable_const.indicator mA), lintegral_indicator_const mA, lintegral_indicator_const mB]
  have hA : ENNReal.ofReal (1 / δ) * μ {u | (F u : ℝ≥0∞) < level μ δ F} ≤ 1 := by
    rw [← height_mul h0]; exact mul_le_mul_right (below_level F) _
  have hB : tie μ δ F * μ {u | (F u : ℝ≥0∞) = level μ δ F} =
      1 - ENNReal.ofReal (1 / δ) * μ {u | (F u : ℝ≥0∞) < level μ δ F} := by
    rcases eq_or_ne (μ {u | (F u : ℝ≥0∞) = level μ δ F}) 0 with h | h
    · have := rest_le (μ := μ) hF h0 h1
      rw [h, mul_zero] at this ⊢
      exact (nonpos_iff_eq_zero.1 this).symm
    · exact ENNReal.div_mul_cancel h (measure_ne_top _ _)
  rw [hB, add_tsub_cancel_of_le hA]

theorem measurable_lowest {F : Z → U → ℝ≥0} (hF : Measurable (uncurry F)) (h1 : δ ≤ 1) :
    Measurable fun p : Z × U => lowest μ δ (F p.1) p.2 := by
  have hF' : Measurable fun p : Z × U => (F p.1 p.2 : ℝ≥0∞) := hF.coe_nnreal_ennreal
  have hq : Measurable fun p : Z × U => level μ δ (F p.1) := (measurable_level hF h1).comp measurable_fst
  have ht : Measurable fun z => tie μ δ (F z) :=
    (measurable_const.sub ((measurable_measure_prodMk_left (measurableSet_lt hF' hq)).const_mul _)).div
      (measurable_measure_prodMk_left (measurableSet_eq_fun hF' hq))
  exact Measurable.ite (measurableSet_lt hF' hq) measurable_const
    (Measurable.ite (measurableSet_eq_fun hF' hq) (ht.comp measurable_fst) measurable_const)

theorem reached_holds : Reached := by
  intro Z U _ _ μ _ F δ hF h0 h1
  have hm : Measurable (uncurry fun z u => (lowest μ δ (F z) u).toNNReal) := (measurable_lowest hF h1).ennreal_toNNReal
  have fin : ∀ z u, lowest μ δ (F z) u ≠ ∞ := fun z u =>
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (lowest_le hF.of_uncurry_left h0 h1 u)
  have hw : ∀ z, Weight μ δ fun u => (lowest μ δ (F z) u).toNNReal := fun z =>
    ⟨hm.of_uncurry_left, fun u => ENNReal.toReal_le_of_le_ofReal (by positivity) (lowest_le hF.of_uncurry_left h0 h1 u),
      by simp only [ENNReal.coe_toNNReal (fin z _)]; exact lintegral_lowest hF.of_uncurry_left h0 h1⟩
  have hq : ∀ z u, (F z u < level μ δ (F z) → ((lowest μ δ (F z) u).toNNReal : ℝ) = 1 / δ) ∧
      (level μ δ (F z) < F z u → (lowest μ δ (F z) u).toNNReal = 0) := fun z u =>
    ⟨fun h => by rw [lowest, if_pos h]; exact ENNReal.toReal_ofReal (by positivity),
      fun h => by rw [lowest, if_neg h.not_gt, if_neg h.ne']; rfl⟩
  have he := fun z => envelope_eq hF.of_uncurry_left (hw z) (hq z)
  refine ⟨⟨_, _, hm, fun z => ⟨hw z, he z, hq z⟩⟩, ?_⟩
  simp only [he]
  exact (hm.coe_nnreal_ennreal.mul hF.coe_nnreal_ennreal).lintegral_prod_right'

theorem coins_holds : Coins := by
  intro U Ω _ _ μ _ ν _ F δ hF
  have hF' : Measurable fun u => (F u : ℝ≥0∞) := hF.coe_nnreal_ennreal
  refine le_antisymm (le_iInf₂ fun w hw => ?_) (le_iInf₂ fun w hw => ?_)
  · have hW : Measurable fun u => (w u : ℝ≥0∞) := hw.1.coe_nnreal_ennreal
    have hv : Weight (μ.prod ν) δ fun p => w p.1 :=
      ⟨hw.1.comp measurable_fst, fun p => hw.2.1 _, ((measurePreserving_fst (μ := μ) (ν := ν)).lintegral_comp hW).trans hw.2.2⟩
    exact (envelope_le hv _).trans_eq ((measurePreserving_fst (μ := μ) (ν := ν)).lintegral_comp (hW.mul hF'))
  · have hW : Measurable fun p => (w p : ℝ≥0∞) := hw.1.coe_nnreal_ennreal
    have hle : ∀ u, ∫⁻ ω, w (u, ω) ∂ν ≤ ENNReal.ofReal (1 / δ) := fun u =>
      (lintegral_mono fun ω => hw.le_height _).trans (by simp)
    have fin : ∀ u, ∫⁻ ω, w (u, ω) ∂ν ≠ ∞ := fun u => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hle u)
    have hpos : ∀ u : U, 0 ≤ 1 / δ := fun u => by
      obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure ν
      exact (w (u, ω)).2.trans (hw.2.1 _)
    have hv : Weight μ δ fun u => (∫⁻ ω, w (u, ω) ∂ν).toNNReal :=
      ⟨hW.lintegral_prod_right'.ennreal_toNNReal, fun u => ENNReal.toReal_le_of_le_ofReal (hpos u) (hle u), by
        simp only [ENNReal.coe_toNNReal (fin _)]
        rw [← lintegral_prod _ hW.aemeasurable, hw.2.2]⟩
    refine (envelope_le hv _).trans_eq ?_
    rw [lintegral_prod (fun p => (w p : ℝ≥0∞) * F p.1) (hW.mul (hF'.comp measurable_fst)).aemeasurable]
    refine lintegral_congr fun u => ?_
    rw [ENNReal.coe_toNNReal (fin _)]
    exact (lintegral_mul_const _ (hW.comp measurable_prodMk_left)).symm

theorem products_holds : Products := by
  intro T U _ μ _ F δ δ' hF h0 h1 hδ
  have ex : ∀ j, ∃ w, Weight (μ j) (δ' j) w ∧ envelope (μ j) (δ' j) (F j) = ∫⁻ u, w u * F j u ∂μ j := fun j => by
    obtain ⟨⟨w, q, -, h⟩, -⟩ := reached_holds Unit U (μ j) (fun _ => F j) (δ' j) ((hF j).comp measurable_snd)
      (h1 j).1 (h1 j).2
    exact ⟨w (), (h ()).1, (h ()).2.1⟩
  choose w hw he using ex
  have hW : ∀ j, Measurable fun u => (w j u : ℝ≥0∞) := fun j => (hw j).1.coe_nnreal_ennreal
  have hv : Weight (Measure.pi μ) δ fun u => ∏ j, w j (u j) := by
    refine ⟨Finset.measurable_prod _ fun j _ => (hw j).1.comp (measurable_pi_apply j), fun u => ?_, ?_⟩
    · rw [NNReal.coe_prod]
      refine (Finset.prod_le_prod₀ (fun j _ => (w j _).2) fun j _ => (hw j).2.1 (u j)).trans ?_
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      exact one_div_le_one_div_of_le h0 hδ
    · simp only [ENNReal.ofNNReal_finsetProd]
      rw [Gauss.lintegral_pi_prod μ hW]
      exact Finset.prod_eq_one fun j _ => (hw j).2.2
  refine (envelope_le hv _).trans_eq ?_
  simp only [ENNReal.ofNNReal_finsetProd, ← Finset.prod_mul_distrib, he]
  exact Gauss.lintegral_pi_prod μ fun j => (hW j).mul (hF j).coe_nnreal_ennreal

end LowerBounds.Reject.AnyLaw
