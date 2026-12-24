import LowerBounds.Reject.AnyLaw.Shares.Proof.BoundPair
import LowerBounds.Reject.AnyLaw.Proof.PlainFixed
/-! # Pieces and coins at fixed data and fixed shares -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Shares.Fixed
open MeasureTheory Function Finset Real
open LowerBounds.Reject.AnyLaw.One (side others)
open scoped ENNReal NNReal

/-- Two pairs of integrals change places. -/
theorem swap_pairs {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d]
    {F : A → B → C → D → ℝ≥0∞} (hF : Measurable fun p : (A × B) × C × D => F p.1.1 p.1.2 p.2.1 p.2.2) :
    ∫⁻ s, ∫⁻ t, ∫⁻ u, ∫⁻ v, F s t u v ∂d ∂c ∂b ∂a = ∫⁻ u, ∫⁻ v, ∫⁻ s, ∫⁻ t, F s t u v ∂b ∂a ∂d ∂c := by
  have h := lintegral_lintegral_swap (μ := a.prod b) (ν := c.prod d) (f := fun p q => F p.1 p.2 q.1 q.2) hF.aemeasurable
  rw [lintegral_prod _ hF.lintegral_prod_right'.aemeasurable, lintegral_prod _ hF.lintegral_prod_left'.aemeasurable] at h
  refine Eq.trans (lintegral_congr fun s => lintegral_congr fun t => ?_)
    (h.trans (lintegral_congr fun u => lintegral_congr fun v => ?_))
  · exact (lintegral_prod _ (hF.comp (measurable_prodMk_left (x := (s, t)))).aemeasurable).symm
  · exact lintegral_prod _ (hF.comp (measurable_prodMk_right (y := (u, v)))).aemeasurable

/-- A new draw of a part moves a function by at most twice its distance to any function that ignores this part. -/
theorem redraw_le {X : Type} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν] {r : X → X → X}
    (hr : MeasurePreserving (fun p : X × X => r p.1 p.2) (ν.prod ν) ν) (hrr : ∀ u y y', r (r u y) y' = r u y')
    {h s : X → ℝ} (hh : Measurable h) (hs : Measurable s) (hi : ∀ u y, s (r u y) = s u) :
    ∫⁻ u, ∫⁻ y, ENNReal.ofReal ((h u - h (r u y)) ^ 2) ∂ν ∂ν ≤ 2 * ∫⁻ u, ENNReal.ofReal ((h u - s u) ^ 2) ∂ν := by
  have two : ∀ {φ : X → ℝ≥0∞}, Measurable φ → ∫⁻ u, φ u ∂ν = ∫⁻ u, ∫⁻ y, φ (r u y) ∂ν ∂ν := fun hφ => by
    rw [← hr.lintegral_comp hφ, lintegral_prod _ (by exact (hφ.comp hr.measurable).aemeasurable)]
  rw [two (φ := fun u => ∫⁻ y, ENNReal.ofReal ((h u - h (r u y)) ^ 2) ∂ν)
    (((hh.comp measurable_fst).sub (hh.comp hr.measurable)).pow_const 2).ennreal_ofReal.lintegral_prod_right',
    two (φ := fun u => ENNReal.ofReal ((h u - s u) ^ 2)) ((hh.sub hs).pow_const 2).ennreal_ofReal,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono fun u => ?_
  simp only [hrr, hi]
  exact Join.pair_le ν (hh.comp (hr.measurable.comp measurable_prodMk_left)) _

variable {T : ℕ} {K G Ω : Type} [MeasurableSpace K] [MeasurableSpace G] [MeasurableSpace Ω] [AddCommGroup G]

/-- The density of the response `z` on the set `A`, for a party with the share `c` and the shift `v`. -/
def dens (coins : Measure Ω) (f : G → ℝ≥0) (A : Set ((K × G) × Ω)) (c : K) (v z : G) : ℝ≥0 :=
  f (z - v) * (side coins A (c, z - v)).toNNReal

omit [MeasurableSpace K] [MeasurableSpace G] in
theorem coe_dens (coins : Measure Ω) [IsProbabilityMeasure coins] (f : G → ℝ≥0) (A : Set ((K × G) × Ω)) (c : K) (v z : G) :
    (dens coins f A c v z : ℝ≥0∞) = f (z - v) * side coins A (c, z - v) := by
  rw [dens, ENNReal.coe_mul, ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.one_ne_top (One.side_le _))]

variable [MeasurableAdd₂ G] [MeasurableNeg G]

theorem measurable_dens (coins : Measure Ω) [IsProbabilityMeasure coins] {f : G → ℝ≥0} (hf : Measurable f)
    {A : Set ((K × G) × Ω)} (hA : MeasurableSet A) {Y : Type} [MeasurableSpace Y] {c : Y → K} {v z : Y → G}
    (hc : Measurable c) (hv : Measurable v) (hz : Measurable z) : Measurable fun y => dens coins f A (c y) (v y) (z y) :=
  (hf.comp (hz.sub hv)).mul ((One.measurable_side hA).comp (hc.prodMk (hz.sub hv))).ennreal_toNNReal

theorem transfer (vol : Measure G) [SigmaFinite vol] [vol.IsAddRightInvariant] (coins : Measure Ω)
    [IsProbabilityMeasure coins] {f : G → ℝ≥0} (hf : Measurable f) {A : Set ((K × G) × Ω)} (hA : MeasurableSet A) (c : K)
    (v : G) {g : G → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ s, A.indicator 1 ((c, s.1), s.2) * g (s.1 + v) ∂(vol.withDensity fun y => f y).prod coins =
      ∫⁻ z, dens coins f A c v z * g z ∂vol := by
  have h1 : Measurable fun s : G × Ω => A.indicator (1 : (K × G) × Ω → ℝ≥0∞) ((c, s.1), s.2) :=
    (measurable_one.indicator hA).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun y => g (y + v) := hg.comp (measurable_add_const v)
  rw [lintegral_prod _ (by exact (h1.mul (h2.comp measurable_fst)).aemeasurable)]
  have e : ∀ y, ∫⁻ ω, A.indicator 1 ((c, y), ω) * g (y + v) ∂coins = side coins A (c, y) * g (y + v) := fun y => by
    rw [lintegral_mul_const _ (by exact h1.comp measurable_prodMk_left), One.side_eq hA]
  simp_rw [e]
  refine (lintegral_withDensity_eq_lintegral_mul _ hf.coe_nnreal_ennreal
    (((One.measurable_side hA).comp measurable_prodMk_left).mul h2)).trans ?_
  rw [← lintegral_sub_right_eq_self _ v]
  refine lintegral_congr fun z => ?_
  simp [coe_dens, mul_assoc]

variable {coins : Fin T → Measure Ω} [∀ i, IsProbabilityMeasure (coins i)] {f : Fin T → G → ℝ≥0}

/-- Pieces and coins on a product of sets, as a density of the responses. -/
theorem transfer_all (vol : Measure G) [SigmaFinite vol] [vol.IsAddRightInvariant] (hf : ∀ i, Measurable (f i))
    (hf1 : ∀ i, ∫⁻ y, f i y ∂vol = 1) {A : Fin T → Set ((K × G) × Ω)} (hA : ∀ i, MeasurableSet (A i)) (c : Fin T → K)
    (v : Fin T → G) {g : (Fin T → G) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∏ i, (A i).indicator 1 ((c i, (x i).1), (x i).2)) * g (fun i => (x i).1 + v i)
        ∂Measure.pi (fun i => (vol.withDensity fun y => f i y).prod (coins i)) =
      ∫⁻ z, (∏ i, (dens (coins i) (f i) (A i) (c i) (v i) (z i) : ℝ≥0∞)) * g z ∂Measure.pi fun _ => vol := by
  have : ∀ i, IsProbabilityMeasure (vol.withDensity fun y => f i y) := fun i => ⟨by simpa using hf1 i⟩
  exact Pi.transfer _ _ (r := fun i (s : G × Ω) => s.1 + v i) (a := fun i s => (A i).indicator 1 ((c i, s.1), s.2))
    (fun _ => measurable_fst.add_const _)
    (fun i => (measurable_one.indicator (hA i)).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    (fun i => (measurable_dens _ (hf i) (hA i) measurable_const measurable_const measurable_id).coe_nnreal_ennreal)
    (fun i => ne_top_of_le_ne_top (by simp) (lintegral_mono (g := fun _ => 1) fun s =>
      Set.indicator_le_self' (fun _ _ => zero_le_one) _))
    (fun i g hg => transfer vol _ (hf i) (hA i) _ _ hg) hg

/-- A function of party `j`'s response against the densities of the others, as a mean over what the others draw. -/
theorem excess (vol : Measure G) [SigmaFinite vol] [vol.IsAddRightInvariant] (hf : ∀ i, Measurable (f i))
    (hf1 : ∀ i, ∫⁻ y, f i y ∂vol = 1) {A : Fin T → Set ((K × G) × Ω)} (hA : ∀ i, MeasurableSet (A i)) (c : Fin T → K)
    (v : Fin T → G) {k : (Fin T → G) → ℝ≥0∞} (hk : Measurable k) (j : Fin T) {r : G → ℝ≥0∞} (hr : Measurable r) :
    ∫⁻ z, (r (z j) * ∏ i ∈ univ.erase j, (dens (coins i) (f i) (A i) (c i) (v i) (z i) : ℝ≥0∞)) * k z
        ∂Measure.pi (fun _ => vol) =
      ∫⁻ x, ∫⁻ z, others A j (fun i => ((c i, (x i).1), (x i).2)) * k (update (fun i => (x i).1 + v i) j z) * r z ∂vol
        ∂Measure.pi fun i => (vol.withDensity fun y => f i y).prod (coins i) := by
  have : ∀ i, IsProbabilityMeasure (vol.withDensity fun y => f i y) := fun i => ⟨by simpa using hf1 i⟩
  have hn : ∀ i {B : Set ((K × G) × Ω)}, MeasurableSet B → Measurable fun z => (dens (coins i) (f i) B (c i) (v i) z : ℝ≥0∞) :=
    fun i B hB => (measurable_dens _ (hf i) hB measurable_const measurable_const measurable_id).coe_nnreal_ennreal
  have h1 : ∫⁻ z, dens (coins j) (f j) Set.univ (c j) (v j) z ∂vol = 1 := by
    simpa using (transfer vol (coins j) (hf j) MeasurableSet.univ (c j) (v j) (measurable_const (a := 1))).symm
  have hA' : ∀ i, MeasurableSet (update A j Set.univ i) := fun i => by
    by_cases hi : i = j
    · subst hi; rw [update_self]; exact MeasurableSet.univ
    · rw [update_of_ne hi]; exact hA i
  have hg : Measurable fun p : (Fin T → G) × G => k (update p.1 j p.2) * r p.2 :=
    (hk.comp measurable_update').mul (hr.comp measurable_snd)
  have hP : Measurable fun z : Fin T → G => ∏ i ∈ univ.erase j, (dens (coins i) (f i) (A i) (c i) (v i) (z i) : ℝ≥0∞) :=
    Finset.measurable_prod _ fun i _ => (hn i (hA i)).comp (measurable_pi_apply i)
  have t := transfer_all (coins := coins) vol hf hf1 hA' c v (hg.lintegral_prod_right' (ν := vol))
  rw [← Pi.resample (fun _ => vol) j (hn j MeasurableSet.univ) h1 (by exact ((hr.comp (measurable_pi_apply j)).mul hP).mul hk)]
  refine Eq.trans (lintegral_congr fun y => ?_) (t.symm.trans (lintegral_congr fun x => ?_))
  · rw [← mul_prod_erase _ _ (mem_univ j), update_self, mul_assoc,
      prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    congr 1
    refine Eq.trans (lintegral_congr fun z => ?_) (lintegral_const_mul _ (hg.comp (measurable_prodMk_left (x := y))))
    rw [update_self, prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    simp only [comp_apply]
    ring
  · rw [One.prod_others A j fun i => ((c i, (x i).1), (x i).2), ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    simp_rw [mul_assoc]

omit [MeasurableSpace K] [MeasurableSpace G] [MeasurableSpace Ω] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] in
/-- All transcripts share one total. -/
theorem all_transcripts {Y H V : Type} [MeasurableSpace Y] [MeasurableSpace H] [Countable V] (κ : Fin T → Measure Y)
    [∀ i, SigmaFinite (κ i)] {g : Fin T → Y → ℝ≥0∞} (hg : ∀ i, Measurable (g i)) {h : Fin T → Y → H}
    (hh : ∀ i, Measurable (h i)) (a : V → Prop) {A : V → Fin T → Set H} (hA : ∀ p i, MeasurableSet (A p i))
    (hdis : ∀ p p' (y : Fin T → H), (a p ∧ ∀ i, y i ∈ A p i) → (a p' ∧ ∀ i, y i ∈ A p' i) → p = p') :
    ∑' p : {p // a p}, ∏ i, ∫⁻ q, g i q * (A p i).indicator 1 (h i q) ∂κ i ≤ ∏ i, ∫⁻ q, g i q ∂κ i := by
  have h2 : ∀ p i, Measurable fun q => g i q * (A p i).indicator 1 (h i q) := fun p i =>
    (hg i).mul ((measurable_one.indicator (hA p i)).comp (hh i))
  simp_rw [fun p => (Pi.lintegral_prod_pi κ (h2 p)).symm]
  rw [← Pi.lintegral_prod_pi κ hg, ← lintegral_tsum fun p => by
      exact (Finset.measurable_prod _ fun i _ => (h2 _ i).comp (measurable_pi_apply i)).aemeasurable]
  refine lintegral_mono fun q => ?_
  simp_rw [prod_mul_distrib (g := fun i => (A _ i).indicator 1 _), ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right' ?_
  by_cases h0 : ∃ p : {p // a p}, ∀ i, h i (q i) ∈ A p i
  · obtain ⟨p, hp⟩ := h0
    rw [tsum_eq_single p fun p' hp' => ?_]
    · exact prod_le_one' fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
    · by_contra hne
      exact hp' (Subtype.ext (hdis _ _ _ ⟨p'.2, fun i => Set.mem_of_indicator_ne_zero
        (prod_ne_zero_iff.1 hne i (mem_univ i))⟩ ⟨p.2, hp⟩))
  · rw [ENNReal.tsum_eq_zero.2 fun p => ?_]
    · exact zero_le_one
    · by_contra hne
      exact h0 ⟨p, fun i => Set.mem_of_indicator_ne_zero (prod_ne_zero_iff.1 hne i (mem_univ i))⟩

end LowerBounds.Reject.AnyLaw.Shares.Fixed
