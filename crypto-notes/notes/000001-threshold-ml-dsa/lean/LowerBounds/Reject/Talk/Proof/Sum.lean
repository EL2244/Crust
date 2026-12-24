import LowerBounds.Reject.Gauss.Proof.Local
/-! # All transcripts share one total -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss
open scoped ENNReal NNReal

/-- The integral of a product of bounded functions against a product of finite measures. -/
theorem lintegral_pi_prod_finite {ι S : Type*} [Fintype ι] [MeasurableSpace S] (ν : ι → Measure S)
    [∀ i, IsFiniteMeasure (ν i)] {f : ι → S → ℝ≥0∞} (hf : ∀ i, Measurable (f i)) (h1 : ∀ i s, f i s ≤ 1) :
    ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν = ∏ i, ∫⁻ s, f i s ∂ν i := by
  have fin : ∀ i, ∫⁻ s, f i s ∂ν i ≠ ∞ := fun i =>
    ne_top_of_le_ne_top (by simp) (lintegral_mono (g := fun _ => 1) (h1 i))
  have hp : ∀ x : ι → S, ∏ i, f i (x i) ≤ 1 := fun x => prod_le_one' fun i _ => h1 i _
  have finp : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi ν ≠ ∞ :=
    ne_top_of_le_ne_top (by simp) (lintegral_mono (g := fun _ => 1) hp)
  have hm : Measurable fun x : ι → S => ∏ i, f i (x i) :=
    Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
  rw [← ENNReal.toReal_eq_toReal_iff' finp (ENNReal.prod_ne_top fun i _ => fin i), ENNReal.toReal_prod,
    ← integral_toReal hm.aemeasurable (ae_of_all _ fun x => (hp x).trans_lt ENNReal.one_lt_top)]
  simp_rw [ENNReal.toReal_prod]
  rw [integral_fintype_prod_eq_prod (fun i s => (f i s).toReal)]
  exact prod_congr rfl fun i _ =>
    integral_toReal (hf i).aemeasurable (ae_of_all _ fun s => (h1 i s).trans_lt ENNReal.one_lt_top)

/-- Transcripts `p` have chances `a p ∏ m p i (x i)` that sum to at most 1 at each tuple of states. If each party's mean of
`m p j` is bounded by `β` times its integral against `ν j`, up to an error, then the chances of all transcripts sum to at
most the product of `β` times the masses, plus the errors. -/
theorem sum_le {ι S P : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [Countable P] (μ ν : ι → Measure S)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsFiniteMeasure (ν i)] {a : P → ℝ≥0∞} {m : P → ι → S → ℝ≥0∞}
    (ha : ∀ p, a p ≤ 1) (hm : ∀ p i, Measurable (m p i)) (hm1 : ∀ p i s, m p i s ≤ 1)
    (hsum : ∀ x : ι → S, ∑' p, a p * ∏ i, m p i (x i) ≤ 1) (β : ℝ≥0∞) (err : P → ι → ℝ≥0∞)
    (hstep : ∀ p j, (a p * ∏ i ∈ univ.erase j, ∫⁻ s, m p i s ∂μ i) * ∫⁻ s, m p j s ∂μ j ≤
      β * ((a p * ∏ i ∈ univ.erase j, ∫⁻ s, m p i s ∂μ i) * ∫⁻ s, m p j s ∂ν j) + err p j) :
    ∑' p, a p * ∏ i, ∫⁻ s, m p i s ∂μ i ≤ ∏ i, β * ν i Set.univ + ∑ j, ∑' p, err p j := by
  have one : ∀ p, a p * ∏ i, ∫⁻ s, m p i s ∂μ i ≤ a p * ∏ i, β * ∫⁻ s, m p i s ∂ν i + ∑ j, err p j := fun p => by
    refine (mul_le_mul_right (prod_le_prod_add univ _ fun i => β * ∫⁻ s, m p i s ∂ν i) _).trans ?_
    rw [mul_add, mul_sum]
    refine add_le_add_right (sum_le_sum fun j _ => ?_) _
    have fin : a p * ∏ i ∈ univ.erase j, ∫⁻ s, m p i s ∂μ i ≠ ∞ :=
      ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top (ha p)) (ENNReal.prod_ne_top fun i _ =>
        ne_top_of_le_ne_top (by simp) (lintegral_mono (g := fun _ => 1) (hm1 p i)))
    rw [mul_comm (_ - _), ← mul_assoc, ENNReal.mul_sub fun _ _ => fin, mul_left_comm _ β]
    exact tsub_le_iff_left.2 (hstep p j)
  have hmp : ∀ p, Measurable fun x : ι → S => a p * ∏ i, m p i (x i) := fun p =>
    (Finset.measurable_prod _ fun i _ => (hm p i).comp (measurable_pi_apply i)).const_mul _
  have all : ∑' p, a p * ∏ i, ∫⁻ s, m p i s ∂ν i ≤ ∏ i, ν i Set.univ := by
    have e : ∀ p, a p * ∏ i, ∫⁻ s, m p i s ∂ν i = ∫⁻ x, a p * ∏ i, m p i (x i) ∂Measure.pi ν := fun p => by
      rw [← lintegral_pi_prod_finite ν (hm p) (hm1 p), lintegral_const_mul' _ _
        (ne_top_of_le_ne_top ENNReal.one_ne_top (ha p))]
    simp_rw [e]
    rw [← lintegral_tsum fun p => (hmp p).aemeasurable, ← Measure.pi_univ]
    exact (lintegral_mono hsum).trans (by simp)
  refine (ENNReal.tsum_le_tsum one).trans ?_
  rw [ENNReal.tsum_add, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  refine add_le_add_left ?_ _
  simp_rw [prod_mul_distrib, mul_left_comm (a _)]
  rw [ENNReal.tsum_mul_left]
  exact mul_le_mul_right all _

end LowerBounds.Reject.Talk
