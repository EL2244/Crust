import Glaze.Proof.Forced

/-! # Glaze, lemma 3: the law of the excess, and the cheaters' scores -/
noncomputable section
namespace Glaze
open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace ENNReal

lemma unif_prob (I : Type) [Fintype I] [Nonempty I] [MeasurableSpace I] [MeasurableSingletonClass I] :
    IsProbabilityMeasure (unif I) := by
  constructor
  rw [unif, Measure.smul_apply, Measure.count_apply_finite _ Set.finite_univ, smul_eq_mul]
  simp only [Set.Finite.toFinset_univ, Finset.card_univ]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

lemma projLaw_prob (n : ℕ) (B : ℝ) : IsProbabilityMeasure (projLaw n B) := by
  have := sphereLaw_prob (Nat.succ_pos n)
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance

lemma projLaw_ae_bound (n : ℕ) (B : ℝ) (hB : 0 ≤ B) : ∀ᵐ ξ ∂projLaw n B, |ξ| ≤ B := by
  rw [projLaw, ae_map_iff (by fun_prop) (measurableSet_le (by fun_prop) measurable_const)]
  filter_upwards [sphereLaw_ae_norm (n + 1)] with u hu
  rw [abs_mul, abs_of_nonneg hB]
  have : |u 0| ≤ ‖u‖ := by simpa using PiLp.norm_apply_le u 0
  nlinarith [abs_nonneg (u 0)]

/-- The law of `ξ` is symmetric. -/
lemma projLaw_neg (n : ℕ) (B : ℝ) : (projLaw n B).map (fun ξ => -ξ) = projLaw n B := by
  rw [projLaw, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : ((fun ξ : ℝ => -ξ) ∘ fun u : Vec (n + 1) => B * u 0) =
      (fun u : Vec (n + 1) => B * u 0) ∘ (LinearIsometryEquiv.neg ℝ (E := Vec (n + 1))) := by
    funext u; simp
  rw [e, ← Measure.map_map (by fun_prop) (LinearIsometryEquiv.neg ℝ).continuous.measurable, sphereInvariant]

lemma integral_projLaw (n : ℕ) (B : ℝ) : ∫ ξ, ξ ∂projLaw n B = 0 := by
  have h : ∫ ξ, ξ ∂projLaw n B = ∫ ξ, -ξ ∂projLaw n B := by
    conv_lhs => rw [← projLaw_neg n B]
    rw [integral_map (by fun_prop : Measurable fun ξ : ℝ => -ξ).aemeasurable (by fun_prop)]
  rw [integral_neg] at h
  linarith

lemma excess_eq (lo hi ξ : ℝ) : excess lo hi ξ = lo * ξ + (hi - lo) * max ξ 0 := by
  unfold excess
  rcases le_total 0 ξ with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -ξ ≤ 0)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -ξ)]; ring

lemma abs_excess_le {lo hi ξ : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi) : |excess lo hi ξ| ≤ hi * |ξ| := by
  unfold excess
  rcases le_total 0 ξ with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : -ξ ≤ 0), abs_of_nonneg h, mul_zero, sub_zero,
      abs_of_nonneg (mul_nonneg (hlo.trans hlh) h)]
  · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -ξ), abs_of_nonpos h, mul_zero, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg hlo (by linarith : 0 ≤ -ξ))]
    nlinarith

theorem excessMean : ExcessMean := by
  intro n B I _ _ _ _ lo hi hB hlh
  have := projLaw_prob n B
  have := unif_prob I
  have hE : Measurable fun p : ℝ × I => excess (lo p.2) (hi p.2) p.1 := by
    unfold excess; exact Measurable.sub ((measurable_of_finite hi).comp measurable_snd |>.mul (by fun_prop))
      ((measurable_of_finite lo).comp measurable_snd |>.mul (by fun_prop))
  have hprob : IsProbabilityMeasure (excessLaw n B I lo hi) := (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have hhi : ∀ j, 0 ≤ hi j := fun j => (hlh j).1.trans (hlh j).2
  have hbound : ∀ᵐ p ∂(projLaw n B).prod (unif I), |excess (lo p.2) (hi p.2) p.1| ≤ B * ∑ j, hi j := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (projLaw_ae_bound n B hB)] with p hp
    calc |excess (lo p.2) (hi p.2) p.1| ≤ hi p.2 * |p.1| := abs_excess_le (hlh p.2).1 (hlh p.2).2
      _ ≤ hi p.2 * B := mul_le_mul_of_nonneg_left hp (hhi _)
      _ ≤ (∑ j, hi j) * B := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (f := hi) (fun j _ => hhi j) (Finset.mem_univ _)) hB
      _ = B * ∑ j, hi j := mul_comm _ _
  refine ⟨hprob, ?_, ?_⟩
  · rw [excessLaw, integral_map hE.aemeasurable (by fun_prop)]
    have hb1 : ∀ᵐ p ∂(projLaw n B).prod (unif I), |p.1| ≤ B :=
      Measure.quasiMeasurePreserving_fst.ae (projLaw_ae_bound n B hB)
    set L := ∑ j, |lo j| with hLdef
    have hL0 : 0 ≤ L := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hL : ∀ j, |lo j| ≤ L := fun j => Finset.single_le_sum (f := fun j => |lo j|)
      (fun j _ => abs_nonneg _) (Finset.mem_univ j)
    have hS : ∀ j, hi j ≤ ∑ j, hi j := fun j => Finset.single_le_sum (f := hi) (fun j _ => hhi j) (Finset.mem_univ _)
    have hml : Measurable fun p : ℝ × I => lo p.2 := (measurable_of_finite lo).comp measurable_snd
    have hmh : Measurable fun p : ℝ × I => hi p.2 := (measurable_of_finite hi).comp measurable_snd
    have hi1 : Integrable (fun p : ℝ × I => p.1 * lo p.2) ((projLaw n B).prod (unif I)) := by
      refine Integrable.of_bound (measurable_fst.mul hml).aestronglyMeasurable (B * L) ?_
      filter_upwards [hb1] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul hp (hL _) (abs_nonneg _) hB
    have hi2 : Integrable (fun p : ℝ × I => (hi p.2 - lo p.2) * max p.1 0) ((projLaw n B).prod (unif I)) := by
      refine Integrable.of_bound ((hmh.sub hml).mul (measurable_fst.max measurable_const)).aestronglyMeasurable
        ((∑ j, hi j + L) * B) ?_
      filter_upwards [hb1] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      have hmax : |max p.1 0| ≤ B := (abs_max_le_max_abs_abs).trans (max_le hp (by simp [hB]))
      have hsub : |hi p.2 - lo p.2| ≤ ∑ j, hi j + L := by
        have h1 := abs_sub (hi p.2) (lo p.2)
        have h2 := hS p.2
        have h3 := hL p.2
        rw [abs_of_nonneg (hhi _)] at h1
        linarith
      exact mul_le_mul hsub hmax (abs_nonneg _) (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hhi j])
    simp_rw [excess_eq]
    rw [show (fun p : ℝ × I => lo p.2 * p.1 + (hi p.2 - lo p.2) * max p.1 0) =
      fun p => p.1 * lo p.2 + (hi p.2 - lo p.2) * max p.1 0 by funext p; ring,
      integral_add hi1 hi2, integral_prod_mul (f := fun ξ : ℝ => ξ) (g := lo), integral_projLaw, zero_mul, zero_add]
    refine integral_nonneg fun p => mul_nonneg (by linarith [(hlh p.2).2]) (le_max_right _ _)
  · rw [excessLaw, ae_map_iff hE.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
    exact hbound

theorem cheaters : Cheaters := by
  intro n m T _ τ _ rot I _ _ _ _ _ lo hi B ε βmax dir key idx β f hHaar hrot hB hlh hdk hβ hf
  have := unif_prob I
  have hE : Measurable fun p : ℝ × I => excess (lo p.2) (hi p.2) p.1 := by
    unfold excess; exact Measurable.sub ((measurable_of_finite hi).comp measurable_snd |>.mul (by fun_prop))
      ((measurable_of_finite lo).comp measurable_snd |>.mul (by fun_prop))
  obtain ⟨hprob, hmean, hbd⟩ := excessMean n B I lo hi hB hlh
  -- one cheater's excess, for a key vector of length `B`
  have hY : ∀ (k : Vec (n + 1)) (i : Fin m), Measurable fun t : T × I =>
      excess (lo (idx i + t.2)) (hi (idx i + t.2)) (-⟪k, rot t.1 (dir i)⟫) := by
    intro k i
    have h1 : Measurable fun t : T × I => (-⟪k, rot t.1 (dir i)⟫, idx i + t.2) := by
      refine Measurable.prodMk ?_ ((measurable_of_finite _).comp measurable_snd)
      exact ((hrot.comp (measurable_fst.prodMk measurable_const)).const_inner).neg
    exact hE.comp h1
  have hlaw : ∀ (k : Vec (n + 1)) (i : Fin m), ‖k‖ = B → (τ.prod (unif I)).map (fun t =>
      excess (lo (idx i + t.2)) (hi (idx i + t.2)) (-⟪k, rot t.1 (dir i)⟫)) = excessLaw n B I lo hi := by
    intro k i hk
    have hs := forcedScore n T τ rot I (dir i) k B (idx i) hHaar hrot (hdk i).1 hk hB
    have h1 : Measurable fun t : T × I => (-⟪k, rot t.1 (dir i)⟫, idx i + t.2) := by
      refine Measurable.prodMk ?_ ((measurable_of_finite _).comp measurable_snd)
      exact ((hrot.comp (measurable_fst.prodMk measurable_const)).const_inner).neg
    rw [excessLaw, ← hs, Measure.map_map hE h1]
    rfl
  have hpi : ∀ k : Fin m → Vec (n + 1), (∀ i, ‖k i‖ = B) →
      (Measure.pi fun _ : Fin m => τ.prod (unif I)).map (fun t i =>
        excess (lo (idx i + (t i).2)) (hi (idx i + (t i).2)) (-⟪k i, rot (t i).1 (dir i)⟫)) =
      Measure.pi fun _ : Fin m => excessLaw n B I lo hi := by
    intro k hk
    have : ∀ i, SigmaFinite ((τ.prod (unif I)).map (fun t =>
        excess (lo (idx i + t.2)) (hi (idx i + t.2)) (-⟪k i, rot t.1 (dir i)⟫))) := fun i => by
      rw [hlaw (k i) i (hk i)]; infer_instance
    rw [Measure.pi_map_pi (fun i => (hY (k i) i).aemeasurable)]
    congr 1; funext i; exact hlaw (k i) i (hk i)
  have hmY : ∀ k : Fin m → Vec (n + 1), Measurable fun (t : Fin m → T × I) (i : Fin m) =>
      excess (lo (idx i + (t i).2)) (hi (idx i + (t i).2)) (-⟪k i, rot (t i).1 (dir i)⟫) :=
    fun k => Measurable.of_eval fun i => (hY (k i) i).comp (measurable_pi_apply i)
  have hfc := continuous_of_convexOn hf
  refine ⟨fun hmono => ?_, fun hanti => ?_⟩
  · have e := hpi key fun i => (hdk i).2
    calc ∫ t, f (∑ i, (-B ^ 2 / 2 + ε + β i * excess (lo (idx i + (t i).2)) (hi (idx i + (t i).2))
          (-⟪key i, rot (t i).1 (dir i)⟫))) ∂Measure.pi (fun _ : Fin m => τ.prod (unif I))
        = ∫ y, f (∑ i, (-B ^ 2 / 2 + ε + β i * y i)) ∂Measure.pi (fun _ : Fin m => excessLaw n B I lo hi) := by
          have hF : AEStronglyMeasurable (fun y : Fin m → ℝ => f (∑ i, (-B ^ 2 / 2 + ε + β i * y i)))
              (Measure.map (fun (t : Fin m → T × I) (i : Fin m) => excess (lo (idx i + (t i).2))
                (hi (idx i + (t i).2)) (-⟪key i, rot (t i).1 (dir i)⟫)) (Measure.pi fun _ : Fin m => τ.prod (unif I))) :=
            (hfc.comp (continuous_finsetSum _ fun i _ =>
              continuous_const.add (continuous_const.mul (continuous_apply i)))).aestronglyMeasurable
          rw [← e, integral_map (hmY key).aemeasurable hF]
      _ ≤ _ := topRadius m (fun _ => excessLaw n B I lo hi) (fun _ => -B ^ 2 / 2 + ε) β βmax (B * ∑ j, hi j) f
          (fun _ => hbd) (fun _ => hmean) hβ hf hmono
  · have e := hpi (fun i => -key i) fun i => by rw [norm_neg]; exact (hdk i).2
    have hg : ConvexOn ℝ Set.univ (fun x => f (-x)) := by
      simpa [Function.comp_def] using hf.comp_linearMap (-LinearMap.id)
    have hgm : Monotone fun x => f (-x) := fun x y hxy => hanti (neg_le_neg hxy)
    have hsum : ∀ (w y : Fin m → ℝ), f (∑ i, (-B ^ 2 / 2 - ε - w i * y i)) = f (-∑ i, (B ^ 2 / 2 + ε + w i * y i)) := by
      intro w y; congr 1; rw [← Finset.sum_neg_distrib]; congr 1; funext i; ring
    calc ∫ t, f (∑ i, (-B ^ 2 / 2 - ε - β i * excess (lo (idx i + (t i).2)) (hi (idx i + (t i).2))
          ⟪key i, rot (t i).1 (dir i)⟫)) ∂Measure.pi (fun _ : Fin m => τ.prod (unif I))
        = ∫ y, f (-∑ i, (B ^ 2 / 2 + ε + β i * y i)) ∂Measure.pi (fun _ : Fin m => excessLaw n B I lo hi) := by
          have hF : AEStronglyMeasurable (fun y : Fin m → ℝ => f (-∑ i, (B ^ 2 / 2 + ε + β i * y i)))
              (Measure.map (fun (t : Fin m → T × I) (i : Fin m) => excess (lo (idx i + (t i).2))
                (hi (idx i + (t i).2)) (-⟪-key i, rot (t i).1 (dir i)⟫)) (Measure.pi fun _ : Fin m => τ.prod (unif I))) :=
            (hfc.comp ((continuous_finsetSum _ fun i _ =>
              continuous_const.add (continuous_const.mul (continuous_apply i))).neg)).aestronglyMeasurable
          rw [← e, integral_map (hmY _).aemeasurable hF]
          refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          simp only [inner_neg_left, neg_neg]
          exact hsum β _
      _ ≤ ∫ y, f (-∑ i, (B ^ 2 / 2 + ε + βmax * y i)) ∂Measure.pi (fun _ : Fin m => excessLaw n B I lo hi) :=
          topRadius m (fun _ => excessLaw n B I lo hi) (fun _ => B ^ 2 / 2 + ε) β βmax (B * ∑ j, hi j)
            (fun x => f (-x)) (fun _ => hbd) (fun _ => hmean) hβ hg hgm
      _ = _ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          exact (hsum (fun _ => βmax) y).symm

end Glaze
