import Moulin.Statement.OneBlock
/-! # Repetition: a gap on one draw shows in many draws, by Hoeffding's inequality -/
noncomputable section
namespace Moulin.OneBlock
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
variable {X : Type} [MeasurableSpace X]

lemma tail (μ : Measure X) [IsProbabilityMeasure μ] (N : ℕ) {S : Set X} (hS : MeasurableSet S) {d : ℝ} (hd : 0 ≤ d) :
    (Measure.pi fun _ : Fin N => μ).real
      {x | N * (μ.real S + d / 2) ≤ ∑ i, S.indicator (fun _ => (1 : ℝ)) (x i)} ≤ Real.exp (-(N * d ^ 2 / 2)) := by
  have hf : Measurable (S.indicator fun _ => (1 : ℝ)) := measurable_const.indicator hS
  have hi : ∫ x, S.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real S := by
    rw [integral_indicator hS]; simp
  have hsub : HasSubgaussianMGF (fun x => S.indicator (fun _ => (1 : ℝ)) x - μ.real S) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := by
    rw [← hi]
    refine hasSubgaussianMGF_of_mem_Icc hf.aemeasurable (ae_of_all _ fun x => ?_)
    by_cases h : x ∈ S <;> simp [h]
  have hind : iIndepFun (fun (i : Fin N) (x : Fin N → X) => S.indicator (fun _ => (1 : ℝ)) (x i) - μ.real S)
      (Measure.pi fun _ : Fin N => μ) :=
    iIndepFun_pi (X := fun _ x => S.indicator (fun _ => (1 : ℝ)) x - μ.real S) fun _ => (hf.sub_const _).aemeasurable
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind (s := univ) (c := fun _ => (‖(1 : ℝ) - 0‖₊ / 2) ^ 2)
    (fun i _ => HasSubgaussianMGF.of_map (Y := fun x : Fin N → X => x i)
      (X := fun x => S.indicator (fun _ => (1 : ℝ)) x - μ.real S) (measurable_pi_apply i).aemeasurable
      (by rw [(measurePreserving_eval (fun _ : Fin N => μ) i).map_eq]; exact hsub))
    (ε := N * d / 2) (by positivity)
  have e : {x : Fin N → X | N * (μ.real S + d / 2) ≤ ∑ i, S.indicator (fun _ => (1 : ℝ)) (x i)} =
      {x | N * d / 2 ≤ ∑ i, (S.indicator (fun _ => (1 : ℝ)) (x i) - μ.real S)} := by
    ext x
    simp only [Set.mem_ofPred_eq, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    constructor <;> intro h <;> linarith
  rw [e]
  refine h.trans (le_of_eq ?_)
  congr 1
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : (N : ℝ) ≠ 0 := by positivity
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    simp only [sub_zero, norm_one]
    field_simp

lemma repetition_pos (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (N : ℕ)
    {bound : ℝ≥0∞ → ℝ≥0∞} (hb : Monotone bound)
    (h : ∀ E, MeasurableSet E → Measure.pi (fun _ : Fin N => μ) E ≤ bound (Measure.pi (fun _ : Fin N => ν) E))
    {S : Set X} (hS : MeasurableSet S) (hd : 0 ≤ μ.real S - ν.real S) :
    ENNReal.ofReal (1 - Real.exp (-(N * (μ.real S - ν.real S) ^ 2 / 2))) ≤
      bound (ENNReal.ofReal (Real.exp (-(N * (μ.real S - ν.real S) ^ 2 / 2)))) := by
  set d := μ.real S - ν.real S with hdef
  set E := {x : Fin N → X | N * (ν.real S + d / 2) ≤ ∑ i, S.indicator (fun _ => (1 : ℝ)) (x i)} with hE
  have hEm : MeasurableSet E := measurableSet_le measurable_const
    (Finset.measurable_sum _ fun i _ => (measurable_const.indicator hS).comp (measurable_pi_apply i))
  have h1 : Measure.pi (fun _ : Fin N => ν) E ≤ ENNReal.ofReal (Real.exp (-(N * d ^ 2 / 2))) := by
    rw [← ofReal_measureReal]; exact ENNReal.ofReal_le_ofReal (tail ν N hS hd)
  have h2 : (Measure.pi fun _ : Fin N => μ).real Eᶜ ≤ Real.exp (-(N * d ^ 2 / 2)) := by
    refine (measureReal_mono ?_).trans (tail μ N hS.compl hd)
    intro x hx
    simp only [hE, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hx ⊢
    have : ∀ i, Sᶜ.indicator (fun _ => (1 : ℝ)) (x i) = 1 - S.indicator (fun _ => (1 : ℝ)) (x i) := fun i => by
      by_cases h : x i ∈ S <;> simp [h]
    simp only [this, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, probReal_compl_eq_one_sub hS]
    have : μ.real S = ν.real S + d := by rw [hdef]; ring
    rw [this]; nlinarith
  rw [probReal_compl_eq_one_sub hEm] at h2
  calc ENNReal.ofReal (1 - Real.exp (-(N * d ^ 2 / 2)))
      ≤ ENNReal.ofReal ((Measure.pi fun _ : Fin N => μ).real E) := ENNReal.ofReal_le_ofReal (by linarith)
    _ = Measure.pi (fun _ : Fin N => μ) E := ofReal_measureReal
    _ ≤ _ := (h E hEm).trans (hb h1)

theorem repetition_holds : Repetition := by
  intro X _ μ ν _ _ N bound hb h S hS
  rcases le_total 0 (μ.real S - ν.real S) with hd | hd
  · exact repetition_pos μ ν N hb h hS hd
  · have e : μ.real Sᶜ - ν.real Sᶜ = -(μ.real S - ν.real S) := by
      rw [probReal_compl_eq_one_sub hS, probReal_compl_eq_one_sub hS]; ring
    have := repetition_pos μ ν N hb h hS.compl (by rw [e]; linarith)
    rwa [e, neg_sq] at this

/-- The numbers: at `2^62` draws the bound of the rejection theorem leaves a gap of `1.2/2^31` at most. -/
lemma gap_of {d : ℝ}
    (h : ENNReal.ofReal (1 - Real.exp (-(((2 ^ 62 : ℕ) : ℝ) * d ^ 2 / 2))) ≤
      1034 / 1000 * ENNReal.ofReal (Real.exp (-(((2 ^ 62 : ℕ) : ℝ) * d ^ 2 / 2))) ^ (511 / 512 : ℝ) + 1 / 2 ^ 135) :
    |d| ≤ gap := by
  by_contra hc
  push Not at hc
  have hg : (0 : ℝ) ≤ gap := by unfold gap; positivity
  have hd : gap ^ 2 ≤ d ^ 2 := by rw [← sq_abs d]; exact pow_le_pow_left₀ hg hc.le 2
  set y := ((2 ^ 62 : ℕ) : ℝ) * d ^ 2 / 2 with hy
  have hy1 : 0.72 ≤ y := by
    rw [hy]; unfold gap at hd; push_cast; nlinarith
  have he : ∀ z : ℝ, 0.718 ≤ z → Real.exp (-z) ≤ 0.4885 := fun z hz => by
    have h5 := Real.sum_le_exp_of_nonneg (x := 0.718) (by norm_num) 5
    have : (1 / 0.4885 : ℝ) ≤ Real.exp z := by
      refine le_trans ?_ (h5.trans (Real.exp_le_exp.2 hz))
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]; norm_num
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    simpa using this
  have h1 : Real.exp (-y) ≤ 0.4885 := he y (by linarith)
  have h2 : Real.exp (-y) ^ (511 / 512 : ℝ) ≤ 0.4885 := by
    rw [← Real.exp_mul, neg_mul]; exact he _ (by nlinarith)
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)] at h
  have e1 : (1034 / 1000 : ℝ≥0∞) = ENNReal.ofReal (1034 / 1000) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  have e2 : (1 / 2 ^ 135 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 ^ 135) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp
  rw [e1, e2, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  have : (1 / 2 ^ 135 : ℝ) ≤ 0.001 := by norm_num
  linarith
end Moulin.OneBlock
