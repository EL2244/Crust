import Glaze.Game.Proof.Figures.Plan
import Glaze.Proof.Cheaters
import Common.Tools.Mean
/-! # Orders between a draw and a measure on the line

A draw lies below a measure for a class of tests if each test has a mean under the draw of at most its integral. -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Function
open Finset hiding image
open scoped ENNReal NNReal
variable {α β ι X : Type}

theorem mean_support (p : PMF α) (h : α → ℝ≥0∞) : mean p h = ∑' a : p.support, p a * h a :=
  (tsum_subtype_eq_of_support_subset (s := p.support) (f := fun a => p a * h a) fun _ ha => left_ne_zero_of_mul ha).symm
theorem lintegral_mean [MeasurableSpace X] (μ : Measure X) (p : PMF α) {g : α → X → ℝ≥0∞}
    (hg : ∀ a, Measurable (g a)) : ∫⁻ x, mean p (fun a => g a x) ∂μ = mean p fun a => ∫⁻ x, g a x ∂μ := by
  have := p.support_countable.to_subtype
  simp only [mean_support]
  rw [lintegral_tsum fun a : p.support => ((hg a).const_mul _).aemeasurable]
  exact tsum_congr fun a => lintegral_const_mul _ (hg a)

/-- Each place of a draw from P may be drawn anew. -/
def Redraws [DecidableEq ι] (P : PMF (ι → α)) (p : ι → PMF α) : Prop :=
  ∀ i g, mean P g = mean (p i) fun a => mean P fun v => g (update v i a)
theorem redraws_indep [Fintype ι] [d : DecidableEq ι] (p : ι → PMF α) : Redraws (indep p) p := fun i g => by
  simp only [indep, mean_map]
  rw [mean_each_update _ (Fintype.equivFin ι i), Equiv.symm_apply_apply]
  simp only [update_comp_eq_of_injective _ (Fintype.equivFin ι).injective]
theorem redraws_unif [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α] [Nonempty (ι → α)] :
    Redraws (Common.unif (ι → α)) fun _ => Common.unif α := fun i φ => by
  let e : α × (ι → α) ≃ α × (ι → α) := Involutive.toPerm (fun y => (y.2 i, update y.2 i y.1)) fun y => by simp
  have := mean_unif_equiv e fun y => φ y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm

/-- The value Y of a draw from p lies below μ, for the tests in T. -/
def Below (T : (ℝ → ℝ) → Prop) (p : PMF α) (Y : α → ℝ) (μ : Measure ℝ) : Prop :=
  ∀ φ, T φ → mean p (fun a => .ofReal (φ (Y a))) ≤ ∫⁻ y, .ofReal (φ y) ∂μ
/-- Sums of independent values lie below the convolution. -/
theorem below_sum [DecidableEq ι] {T : (ℝ → ℝ) → Prop} (shift : ∀ φ a, T φ → T fun x => φ (a + x))
    (meas : ∀ φ, T φ → Measurable φ) {P : PMF (ι → α)} {p : ι → PMF α} (re : Redraws P p) (Y : ι → α → ℝ)
    (μ : ι → Measure ℝ) (ν : Finset ι → Measure ℝ) [∀ i, SFinite (μ i)] [∀ s, SFinite (ν s)] (ν0 : ν ∅ = .dirac 0)
    (step : ∀ i s, i ∉ s → ν (insert i s) = (μ i).conv (ν s)) (s : Finset ι) (h : ∀ i ∈ s, Below T (p i) (Y i) (μ i)) :
    Below T P (fun v => ∑ i ∈ s, Y i (v i)) (ν s) := by
  induction s using Finset.induction_on with
  | empty => intro φ hφ; simp [ν0]
  | insert i s hi ih =>
    intro φ hφ
    have m := meas φ hφ
    have m2 : Measurable (uncurry fun x y : ℝ => ENNReal.ofReal (φ (x + y))) :=
      (m.comp (measurable_fst.add measurable_snd)).ennreal_ofReal
    rw [re i, step i s hi, Measure.lintegral_conv m.ennreal_ofReal, lintegral_lintegral_swap m2.aemeasurable]
    have e (a : α) (v : ι → α) : ∑ j ∈ insert i s, Y j (update v i a j) = Y i a + ∑ j ∈ s, Y j (v j) := by
      rw [sum_insert hi, update_self]
      exact congrArg _ (sum_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_of_not_mem hj hi)])
    simp only [e]
    refine (mean_mono _ fun a _ => ih (fun j hj => h j (mem_insert_of_mem hj)) _ (shift φ (Y i a) hφ)).trans ?_
    rw [← lintegral_mean _ _ (g := fun a y => .ofReal (φ (Y i a + y))) fun a => (m.comp (measurable_const_add _)).ennreal_ofReal]
    refine lintegral_mono fun y => ?_
    simpa only [add_comm y] using h i (mem_insert_self ..) _ (shift φ y hφ)

/-- The convex tests that are not negative. -/
def Cx (φ : ℝ → ℝ) : Prop := ConvexOn ℝ Set.univ φ ∧ ∀ x, 0 ≤ φ x
theorem Cx.shift (φ : ℝ → ℝ) (a : ℝ) (h : Cx φ) : Cx fun x => φ (a + x) :=
  ⟨by simpa [Function.comp_def] using h.1.translate_right a, fun _ => h.2 _⟩
theorem Cx.meas (φ : ℝ → ℝ) (h : Cx φ) : Measurable φ := (continuous_of_convexOn h.1).measurable
theorem Tame.cx {φ : ℝ → ℝ} (h : Tame φ) : Cx φ := ⟨h.1, h.2.2.1⟩
theorem Tame.shift (φ : ℝ → ℝ) (a : ℝ) (h : Tame φ) : Tame fun x => φ (a + x) := by
  obtain ⟨C, s, hC⟩ := h.2.2.2
  refine ⟨(h.cx.shift φ a).1, fun x y hxy => h.2.1 (by linarith), fun _ => h.2.2.1 _, C * exp (s * a), s, fun x => ?_⟩
  rw [mul_assoc, ← exp_add, ← mul_add]
  exact hC _
/-- Jensen's inequality, with no condition on the integral of the test. -/
theorem Cx.jensen [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (h : Cx φ) {f : X → ℝ}
    (hf : Integrable f μ) : .ofReal (φ (∫ x, f x ∂μ)) ≤ ∫⁻ x, .ofReal (φ (f x)) ∂μ := by
  rcases eq_or_ne (∫⁻ x, .ofReal (φ (f x)) ∂μ) ⊤ with t | t
  · exact t ▸ le_top
  have c := continuous_of_convexOn h.1
  have i : Integrable (fun x => φ (f x)) μ := (lintegral_ofReal_ne_top_iff_integrable
    (c.comp_aestronglyMeasurable hf.1) (.of_forall fun _ => h.2 _)).1 t
  rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => h.2 _)]
  exact ENNReal.ofReal_le_ofReal (h.1.map_integral_le c.continuousOn isClosed_univ (.of_forall fun _ => trivial) hf i)

/-- Under a symmetric measure, integrals compare as the sums at a point and its negative. -/
theorem sym_le {μ : Measure ℝ} (hμ : μ.map (fun x => -x) = μ) {f g : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ r, 0 ≤ r → f r + f (-r) ≤ g r + g (-r)) : ∫⁻ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ := by
  have two (u : ℝ → ℝ≥0∞) (hu : Measurable u) : 2 * ∫⁻ x, u x ∂μ = ∫⁻ x, u x + u (-x) ∂μ := by
    rw [lintegral_add_left hu, ← lintegral_map hu measurable_neg, hμ, two_mul]
  rw [← ENNReal.mul_le_mul_iff_right (a := 2) two_ne_zero ENNReal.ofNat_ne_top, two f hf, two g hg]
  refine lintegral_mono fun x => ?_
  rcases le_total 0 x with hx | hx
  · exact h x hx
  · simpa only [neg_neg, add_comm] using h (-x) (neg_nonneg.2 hx)

/-- Tails give means of monotone tests, by layers. -/
theorem layers (p : PMF α) (Y : α → ℝ) (ν : Measure ℝ) (K δ : ℝ≥0∞) (d M : ℝ) (hM : ∀ a ∈ p.support, Y a ≤ M)
    (tails : ∀ x, p.toOuterMeasure {a | x ≤ Y a} ≤ K * ν (Set.Ici (x - d)) + δ) {h : ℝ → ℝ} (mono : Monotone h)
    (pos : ∀ x, 0 ≤ h x) :
    mean p (fun a => .ofReal (h (Y a))) ≤ K * ∫⁻ u, .ofReal (h (u + d)) ∂ν + δ * .ofReal (h M) := by
  have mi (y : ℝ) : Measurable fun t : ℝ => ind (t < y) := Measurable.ite measurableSet_Iio measurable_const measurable_const
  have layer (y : ℝ) : ENNReal.ofReal y = ∫⁻ t in Set.Ioi 0, ind (t < y) := by
    have : (fun t : ℝ => ind (t < y)) = (Set.Iio y).indicator 1 := funext fun t => by simp [ind, Set.indicator]
    rw [this, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio, Set.inter_comm,
      Set.Ioi_inter_Iio, volume_Ioo, sub_zero]
  have hm : Measurable fun u => h (u + d) := mono.measurable.comp (measurable_add_const d)
  have anti : Antitone fun t => ν {u | t < h (u + d)} := fun s t hst => measure_mono fun u hu => hst.trans_lt hu
  rw [lintegral_eq_lintegral_meas_lt ν (.of_forall fun u => pos _) hm.aemeasurable, layer (h M),
    ← lintegral_const_mul _ anti.measurable, ← lintegral_const_mul _ (mi _), ← lintegral_add_right _ ((mi _).const_mul _)]
  simp only [layer (h (Y _))]
  rw [← lintegral_mean _ _ fun a => mi _]
  refine lintegral_mono fun t => ?_
  by_cases ht : t < h M
  · rw [ind_pos ht, mul_one, mean, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun S => ?_
    rcases (S.filter fun a => t < h (Y a)).eq_empty_or_nonempty with e | ne
    · refine (sum_eq_zero fun a ha => ?_).trans_le zero_le
      rw [ind_neg fun c => notMem_empty a (e ▸ mem_filter.2 ⟨ha, c⟩), mul_zero]
    obtain ⟨a₀, h₀, least⟩ := exists_min_image _ Y ne
    refine le_trans ?_ ((tails (Y a₀)).trans (add_le_add (mul_le_mul_right (measure_mono fun u hu => ?_) _) le_rfl))
    · rw [← mean_ind]
      refine (sum_le_sum fun a ha => mul_le_mul_right ?_ _).trans (ENNReal.sum_le_tsum _)
      exact ind_mono fun c => least a (mem_filter.2 ⟨ha, c⟩)
    · exact (mem_filter.1 h₀).2.trans_le (mono (sub_le_iff_le_add.1 hu))
  · refine (mean_le _ fun a ha => ?_).trans zero_le
    exact (ind_neg fun c => ht (c.trans_le (mono (hM a ha)))).le

end Glaze.Game.Qty
