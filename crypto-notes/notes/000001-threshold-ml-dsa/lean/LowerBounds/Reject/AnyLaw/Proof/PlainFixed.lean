import LowerBounds.Reject.AnyLaw.Proof.PlainOne
import LowerBounds.Reject.Gauss.Proof.Local
/-! # All parties at fixed data

On one transcript the density of the responses is a product. It exceeds the product of the weighted densities by at most
what each party adds, and that excess is paid by the party's error. All transcripts share one total. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.One
open MeasureTheory Function Finset Real
open LowerBounds.Reject.Gauss (hell)
open scoped ENNReal NNReal

variable {T : ℕ} {U G Ω : Type} [MeasurableSpace U] [MeasurableSpace G] [MeasurableSpace Ω] [AddCommGroup G]

open Classical in
/-- One if all parties but `j` hold values in their sets, and zero if not. -/
def others (A : Fin T → Set ((U × G) × Ω)) (j : Fin T) (x : Fin T → (U × G) × Ω) : ℝ≥0 :=
  if ∀ i, i ≠ j → x i ∈ A i then 1 else 0

omit [MeasurableSpace U] [MeasurableSpace G] [MeasurableSpace Ω] [AddCommGroup G] in
theorem prod_others (A : Fin T → Set ((U × G) × Ω)) (j : Fin T) (x : Fin T → (U × G) × Ω) :
    ∏ i, (update A j Set.univ i).indicator (1 : (U × G) × Ω → ℝ≥0∞) (x i) = others A j x := by
  unfold others
  split_ifs with hx
  · refine prod_eq_one fun i _ => Set.indicator_of_mem ?_ _
    by_cases hi : i = j
    · subst hi; rw [update_self]; trivial
    · rw [update_of_ne hi]; exact hx i hi
  · obtain ⟨i, hi, hx⟩ : ∃ i, i ≠ j ∧ x i ∉ A i := by simpa using hx
    exact prod_eq_zero (mem_univ i) (Set.indicator_of_notMem (by rwa [update_of_ne hi]) _)

omit [MeasurableSpace U] [MeasurableSpace G] [AddCommGroup G] in
/-- The chance over `j`'s coins of a product of sets splits into the others' sets and `j`'s. -/
theorem coins_update (coins : Measure Ω) (A : Fin T → Set ((U × G) × Ω)) (j : Fin T) (x : Fin T → (U × G) × Ω)
    (s : U × G) : coins.real {ω | ∀ i, update x j (s, ω) i ∈ A i} = (side coins (A j) s).toReal * others A j x := by
  unfold others
  split_ifs with hx
  · rw [NNReal.coe_one, mul_one, Measure.real, side]
    congr 2; ext ω
    refine ⟨fun h => by simpa using h j, fun h i => ?_⟩
    by_cases hi : i = j
    · subst hi; rw [update_self]; exact h
    · rw [update_of_ne hi]; exact hx i hi
  · obtain ⟨i, hi, hx⟩ : ∃ i, i ≠ j ∧ x i ∉ A i := by simpa using hx
    rw [NNReal.coe_zero, mul_zero, Measure.real, measure_mono_null (t := ∅) (fun ω h => hx ?_) measure_empty]
    · rfl
    · simpa [update_of_ne hi] using h i

variable [MeasurableAdd₂ G] [MeasurableNeg G] {key : Fin T → Measure U} [∀ i, IsProbabilityMeasure (key i)]
  {coins : Fin T → Measure Ω} [∀ i, IsProbabilityMeasure (coins i)] {f : Fin T → G → ℝ≥0} {v : U → G}
  {w : Fin T → G → U → ℝ≥0}

/-- The honest states on a product of sets, as a density of the responses. -/
theorem transfer_all (vol : Measure G) [SigmaFinite vol] [vol.IsAddRightInvariant] (hf : ∀ i, Measurable (f i))
    (hf1 : ∀ i, ∫⁻ y, f i y ∂vol = 1) (hv : Measurable v) {A : Fin T → Set ((U × G) × Ω)} (hA : ∀ i, MeasurableSet (A i))
    {g : (Fin T → G) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, (∏ i, (A i).indicator 1 (x i)) * g (fun i => (x i).1.2 + v (x i).1.1)
        ∂Measure.pi (fun i => ((key i).prod (vol.withDensity fun y => f i y)).prod (coins i)) =
      ∫⁻ z, (∏ i, dens (key i) (coins i) (f i) v (fun _ _ => 1) (A i) (z i)) * g z ∂Measure.pi fun _ => vol := by
  have : ∀ i, IsProbabilityMeasure (vol.withDensity fun y => f i y) := fun i => ⟨by simpa using hf1 i⟩
  exact Pi.transfer _ _ (r := fun _ (x : (U × G) × Ω) => x.1.2 + v x.1.1)
    (fun _ => measurable_fst.snd.add (hv.comp measurable_fst.fst)) (fun i => measurable_one.indicator (hA i))
    (fun i => measurable_dens (hf i) hv measurable_const (hA i))
    (fun i => by rw [lintegral_indicator_one (hA i)]; exact measure_ne_top _ _)
    (fun i g hg => transfer vol (hf i) hv (hA i) hg) hg

/-- What party `j` adds, as a mean over what the others hold. -/
theorem excess (vol : Measure G) [SigmaFinite vol] [vol.IsAddRightInvariant] (hf : ∀ i, Measurable (f i))
    (hf1 : ∀ i, ∫⁻ y, f i y ∂vol = 1) (hv : Measurable v) {A : Fin T → Set ((U × G) × Ω)} (hA : ∀ i, MeasurableSet (A i))
    {k : (Fin T → G) → ℝ≥0∞} (hk : Measurable k) (j : Fin T) {r : G → ℝ≥0∞} (hr : Measurable r) :
    ∫⁻ z, (r (z j) * ∏ i ∈ univ.erase j, dens (key i) (coins i) (f i) v (fun _ _ => 1) (A i) (z i)) * k z
        ∂Measure.pi (fun _ => vol) =
      ∫⁻ x, ∫⁻ z, others A j x * k (update (fun i => (x i).1.2 + v (x i).1.1) j z) * r z ∂vol
        ∂Measure.pi fun i => ((key i).prod (vol.withDensity fun y => f i y)).prod (coins i) := by
  have : ∀ i, IsProbabilityMeasure (vol.withDensity fun y => f i y) := fun i => ⟨by simpa using hf1 i⟩
  have hn := fun i => measurable_dens (key := key i) (coins := coins i) (w := fun _ _ => 1) (hf i) hv measurable_const (hA i)
  have hU := measurable_dens (key := key j) (coins := coins j) (w := fun _ _ => 1) (hf j) hv measurable_const
    MeasurableSet.univ
  have h1 : ∫⁻ z, dens (key j) (coins j) (f j) v (fun _ _ => 1) Set.univ z ∂vol = 1 := by
    simpa using (transfer (key := key j) (coins := coins j) vol (hf j) hv MeasurableSet.univ
      (measurable_const (a := 1))).symm
  have hA' : ∀ i, MeasurableSet (update A j Set.univ i) := fun i => by
    by_cases hi : i = j
    · subst hi; rw [update_self]; exact MeasurableSet.univ
    · rw [update_of_ne hi]; exact hA i
  have hg : Measurable fun p : (Fin T → G) × G => k (update p.1 j p.2) * r p.2 :=
    (hk.comp measurable_update').mul (hr.comp measurable_snd)
  have hP : Measurable fun z : Fin T → G => ∏ i ∈ univ.erase j, dens (key i) (coins i) (f i) v (fun _ _ => 1) (A i) (z i) :=
    Finset.measurable_prod _ fun i _ => (hn i).comp (measurable_pi_apply i)
  have t := transfer_all (key := key) (coins := coins) vol hf hf1 hv hA' (hg.lintegral_prod_right' (ν := vol))
  rw [← Pi.resample (fun _ => vol) j hU h1 (by exact ((hr.comp (measurable_pi_apply j)).mul hP).mul hk)]
  refine Eq.trans (lintegral_congr fun y => ?_) (t.symm.trans (lintegral_congr fun x => ?_))
  · rw [← mul_prod_erase _ _ (mem_univ j), update_self, mul_assoc,
      prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    congr 1
    refine Eq.trans (lintegral_congr fun z => ?_) (lintegral_const_mul _ (hg.comp (measurable_prodMk_left (x := y))))
    rw [update_self, prod_congr rfl fun i hi => by rw [update_of_ne (ne_of_mem_erase hi)]]
    simp only [comp_apply]
    ring
  · rw [prod_others, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    simp_rw [mul_assoc]

omit [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G] in
/-- A product exceeds another by at most what each factor adds, under an integral. -/
theorem telescope (ν : Measure (Fin T → G)) {n b : Fin T → G → ℝ≥0∞} (hn : ∀ i, Measurable (n i))
    (hb : ∀ i, Measurable (b i)) {k : (Fin T → G) → ℝ≥0∞} (hk : Measurable k) :
    ∫⁻ z, (∏ i, n i (z i)) * k z ∂ν ≤ ∫⁻ z, (∏ i, b i (z i)) * k z ∂ν +
      ∑ j, ∫⁻ z, ((n j (z j) - b j (z j)) * ∏ i ∈ univ.erase j, n i (z i)) * k z ∂ν := by
  refine (lintegral_mono fun z => mul_le_mul_left (Gauss.prod_le_prod_add univ _ fun i => b i (z i)) _).trans ?_
  simp_rw [add_mul, sum_mul]
  rw [lintegral_add_left (by fun_prop), lintegral_finsetSum _ fun j _ => by fun_prop]

/-- One transcript. -/
theorem one_transcript (h1 : WeightedMean) (vol : Measure G) [SigmaFinite vol] [vol.IsAddRightInvariant]
    (hf : ∀ i, Measurable (f i)) (hf1 : ∀ i, ∫⁻ y, f i y ∂vol = 1) (hv : Measurable v)
    (hw : ∀ i, Measurable (uncurry (w i))) {δ x : ℝ} (hδ : 0 < δ) (hw1 : ∀ i z, Weight (key i) δ (w i z)) (hx : 0 < x)
    (hx1 : 0 < T → x < 1) {A : Fin T → Set ((U × G) × Ω)} (hA : ∀ i, MeasurableSet (A i)) {k : (Fin T → G) → ℝ≥0}
    (hk : Measurable k) (S : Fin T → (Fin T → (U × G) × Ω) → G → ℝ≥0) :
    ∫⁻ y, (∏ i, (A i).indicator 1 (y i)) * k (fun i => (y i).1.2 + v (y i).1.1)
        ∂Measure.pi (fun i => ((key i).prod (vol.withDensity fun y => f i y)).prod (coins i)) ≤
      ∫⁻ z, (∏ i, ENNReal.ofReal (1 / (1 - x)) * dens (key i) (coins i) (f i) v (w i) (A i) (z i)) * k z
        ∂Measure.pi (fun _ => vol) +
      ∑ j, ENNReal.ofReal ((1 + 1 / √δ) ^ 2 / x) * ∫⁻ y, ∫⁻ z, ∫⁻ u, ENNReal.ofReal (hell (f j (z - v u) *
        ((side (coins j) (A j) (u, z - v u)).toReal * (others A j y * k (update (fun i => (y i).1.2 + v (y i).1.1) j z))))
          (S j y z)) ∂key j ∂vol ∂Measure.pi fun i => ((key i).prod (vol.withDensity fun y => f i y)).prod (coins i) := by
  have hn := fun i => measurable_dens (key := key i) (coins := coins i) (w := fun _ _ => 1) (hf i) hv measurable_const (hA i)
  have hb := fun i => (measurable_dens (key := key i) (coins := coins i) (hf i) hv (hw i) (hA i)).const_mul
    (ENNReal.ofReal (1 / (1 - x)))
  have hk' := hk.coe_nnreal_ennreal
  rw [transfer_all vol hf hf1 hv hA hk']
  refine (telescope _ hn hb hk').trans (add_le_add_right (sum_le_sum fun j _ => ?_) _)
  refine (excess vol hf hf1 hv hA hk' j ((hn j).sub (hb j))).trans_le ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun y => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun z => ?_
  have := point (coins := coins j) h1 (hf j) hv (hA j) hδ hx (hx1 j.pos) z
    (hw1 j z) (others A j y * k (update (fun i => (y i).1.2 + v (y i).1.1) j z)) (S j y z)
  rwa [ENNReal.coe_mul, NNReal.coe_mul] at this

/-- All transcripts share one total: disjoint products of sets have weighted densities whose products sum to at most the
product of the weighted means. -/
theorem all_transcripts (hf : ∀ i, Measurable (f i)) (hv : Measurable v) (hw : ∀ i z, Measurable (w i z)) {V : Type}
    [Countable V] (a : V → Prop) {A : V → Fin T → Set ((U × G) × Ω)} (hA : ∀ p i, MeasurableSet (A p i))
    (hdis : ∀ p p' (y : Fin T → (U × G) × Ω), (a p ∧ ∀ i, y i ∈ A p i) → (a p' ∧ ∀ i, y i ∈ A p' i) → p = p')
    (z : Fin T → G) :
    ∑' p : {p // a p}, ∏ i, dens (key i) (coins i) (f i) v (w i) (A p i) (z i) ≤
      ∏ i, ∫⁻ u, w i (z i) u * f i (z i - v u) ∂key i := by
  have hz : ∀ i, Measurable fun u => z i - v u := fun i => measurable_const.sub hv
  have h1 : ∀ i, Measurable fun u => (w i (z i) u * f i (z i - v u) : ℝ≥0∞) := fun i =>
    (hw i _).coe_nnreal_ennreal.mul ((hf i).comp (hz i)).coe_nnreal_ennreal
  have h2 : ∀ p i, Measurable fun q : U × Ω => (w i (z i) q.1 * f i (z i - v q.1) : ℝ≥0∞) *
      (A p i).indicator 1 ((q.1, z i - v q.1), q.2) := fun p i => ((h1 i).comp measurable_fst).mul
    ((measurable_one.indicator (hA p i)).comp ((measurable_fst.prodMk ((hz i).comp measurable_fst)).prodMk measurable_snd))
  have e : ∀ i, ∫⁻ u, w i (z i) u * f i (z i - v u) ∂key i =
      ∫⁻ q, w i (z i) q.1 * f i (z i - v q.1) ∂(key i).prod (coins i) := fun i => by
    rw [lintegral_prod _ (by exact ((h1 i).comp measurable_fst).aemeasurable)]; simp
  simp_rw [fun p i => dens_eq (key := key i) (coins := coins i) (hf i) hv (hA p i) (z i) (hw i _), e,
    fun p => (Pi.lintegral_prod_pi (fun i => (key i).prod (coins i)) (h2 p)).symm]
  rw [← Pi.lintegral_prod_pi (fun i => (key i).prod (coins i)) fun i => by exact (h1 i).comp measurable_fst,
    ← lintegral_tsum fun p => by
      exact (Finset.measurable_prod _ fun i _ => (h2 _ i).comp (measurable_pi_apply i)).aemeasurable]
  refine lintegral_mono fun q => ?_
  simp_rw [prod_mul_distrib (g := fun i => (A _ i).indicator 1 _), ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right' ?_
  by_cases h : ∃ p : {p // a p}, ∀ i, (((q i).1, z i - v (q i).1), (q i).2) ∈ A p i
  · obtain ⟨p, hp⟩ := h
    rw [tsum_eq_single p fun p' hp' => ?_]
    · exact prod_le_one' fun i _ => Set.indicator_le_self' (fun _ _ => zero_le_one) _
    · by_contra hne
      exact hp' (Subtype.ext (hdis _ _ _ ⟨p'.2, fun i => Set.mem_of_indicator_ne_zero
        (prod_ne_zero_iff.1 hne i (mem_univ i))⟩ ⟨p.2, hp⟩))
  · rw [ENNReal.tsum_eq_zero.2 fun p => ?_]
    · exact zero_le_one
    · by_contra hne
      exact h ⟨p, fun i => Set.mem_of_indicator_ne_zero (prod_ne_zero_iff.1 hne i (mem_univ i))⟩

end LowerBounds.Reject.AnyLaw.One
