import Graupel.Proof.Rejection.HermSpec

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Nat

namespace Mldsa.LawG

lemma shell_pointwise {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) (τ : ℕ → ℝ) (hτ : ∀ i, 0 ≤ τ i) (n : ℕ) :
    t ^ p ≤ τ 0 ^ p + ∑ i ∈ range n, (if τ i < t then τ (i + 1) ^ p else 0)
      + (if τ n < t then t ^ p else 0) := by
  induction n with
  | zero =>
    simp only [range_zero, sum_empty, add_zero]
    split_ifs with h
    · have := Real.rpow_nonneg (hτ 0) p; linarith
    · have := Real.rpow_le_rpow ht (not_lt.1 h) hp.le; linarith
  | succ n ih =>
    rw [sum_range_succ]
    have h1 : 0 ≤ τ (n + 1) ^ p := Real.rpow_nonneg (hτ _) p
    have h2 : 0 ≤ t ^ p := Real.rpow_nonneg ht p
    have key : (if τ n < t then t ^ p else 0) ≤
        (if τ n < t then τ (n + 1) ^ p else 0) + (if τ (n + 1) < t then t ^ p else 0) := by
      by_cases ha : τ n < t <;> by_cases hb : τ (n + 1) < t <;> simp only [ha, hb, if_true, if_false]
      · linarith
      · have := Real.rpow_le_rpow ht (not_lt.1 hb) hp.le; linarith
      · linarith
      · linarith
    linarith

lemma holder_set {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (g : α → ℝ) {p P : ℝ} (hg : Measurable g) (hp : 0 < p) (hP : p < P)
    (hI : Integrable (fun y => |g y| ^ P) μ) {A : Set α} (hA : MeasurableSet A) :
    ∫ y, |g y| ^ p * A.indicator (fun _ => (1 : ℝ)) y ∂μ ≤
      (∫ y, |g y| ^ P ∂μ) ^ (p / P) * μ.real A ^ (1 - p / P) := by
  have hP0 : 0 < P := hp.trans hP
  have hd : 0 < P - p := sub_pos.2 hP
  have hc : (P / p).HolderConjugate (P / (P - p)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hp).2 hP, ?_⟩
    field_simp
    ring
  have hm : Measurable fun y => |g y| ^ p := (continuous_abs.measurable.comp hg).pow_const p
  have hpow : ∀ y, (|g y| ^ p) ^ (P / p) = |g y| ^ P := fun y => by
    rw [← Real.rpow_mul (abs_nonneg _)]; congr 1; field_simp
  have h1 : MemLp (fun y => |g y| ^ p) (ENNReal.ofReal (P / p)) μ := by
    rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable
      (by simpa using div_pos hP0 hp) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_pos hP0 hp).le]
    refine hI.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), hpow]
  have h2 : MemLp (A.indicator fun _ => (1 : ℝ)) (ENNReal.ofReal (P / (P - p))) μ :=
    (memLp_const 1).indicator hA
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Filter.Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg (g y)) p)
    (Filter.Eventually.of_forall fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y) h1 h2
  have e2 : ∫ y, (A.indicator (fun _ => (1 : ℝ)) y) ^ (P / (P - p)) ∂μ = μ.real A := by
    have : (fun y => (A.indicator (fun _ => (1 : ℝ)) y) ^ (P / (P - p))) =
        A.indicator fun _ => (1 : ℝ) := by
      funext y
      by_cases hy : y ∈ A
      · simp [hy]
      · simp [hy, Real.zero_rpow (div_pos hP0 hd).ne']
    rw [this, integral_indicator hA]; simp
  simp only [hpow] at h
  rw [e2] at h
  have a1 : 1 / (P / p) = p / P := by field_simp
  have a2 : 1 / (P / (P - p)) = 1 - p / P := by field_simp
  rwa [a1, a2] at h

theorem herm_shells : HermSpec.Shells := by
  intro α _ μ _ g p P n τ e hg hp hP hI hτ he
  have hab : Measurable fun y => |g y| := continuous_abs.measurable.comp hg
  have hm : Measurable fun y => |g y| ^ p := hab.pow_const p
  have hIp : Integrable (fun y => |g y| ^ p) μ := by
    refine ((integrable_const (1 : ℝ)).add hI).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    simp only [Pi.add_apply]
    have h0 := Real.rpow_nonneg (abs_nonneg (g y)) P
    rcases le_total (|g y|) 1 with h | h
    · have := Real.rpow_le_one (abs_nonneg _) h hp.le; linarith
    · have := Real.rpow_le_rpow_of_exponent_le h hP.le; linarith
  refine ⟨hIp, ?_⟩
  set A : ℕ → Set α := fun i => {y | τ i < |g y|} with hAdef
  have hA : ∀ i, MeasurableSet (A i) := fun i => measurableSet_lt measurable_const hab
  have i1 : ∀ i, Integrable ((A i).indicator fun _ => τ (i + 1) ^ p) μ :=
    fun i => (integrable_const _).indicator (hA i)
  have i2 : Integrable (fun y => |g y| ^ p * (A n).indicator (fun _ => (1 : ℝ)) y) μ := by
    refine (hIp.indicator (hA n)).congr (Filter.Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ A n <;> simp [hy]
  have i3 : Integrable (fun y => ∑ i ∈ range n, (A i).indicator (fun _ => τ (i + 1) ^ p) y) μ :=
    integrable_finsetSum _ fun i _ => i1 i
  have hle : ∫ y, |g y| ^ p ∂μ ≤ ∫ y, (τ 0 ^ p
      + ∑ i ∈ range n, (A i).indicator (fun _ => τ (i + 1) ^ p) y)
      + |g y| ^ p * (A n).indicator (fun _ => (1 : ℝ)) y ∂μ := by
    refine integral_mono hIp (((integrable_const _).add i3).add i2) fun y => ?_
    have := shell_pointwise hp (abs_nonneg (g y)) τ hτ n
    simp only [Set.indicator_apply, hAdef, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    exact this
  have i4 : Integrable (fun y => τ 0 ^ p
      + ∑ i ∈ range n, (A i).indicator (fun _ => τ (i + 1) ^ p) y) μ := (integrable_const _).add i3
  rw [integral_add i4 i2, integral_add (integrable_const _) i3,
    integral_finsetSum _ fun i _ => i1 i] at hle
  have s1 : ∑ i ∈ range n, ∫ y, (A i).indicator (fun _ => τ (i + 1) ^ p) y ∂μ ≤
      ∑ i ∈ range n, e i * τ (i + 1) ^ p := by
    refine sum_le_sum fun i hi => ?_
    rw [integral_indicator (hA i)]
    simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply, Set.univ_inter,
      smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (he i (mem_range.1 hi).le) (Real.rpow_nonneg (hτ _) _)
  have s2 := holder_set μ g hg hp hP hI (hA n)
  have hP0 : 0 < P := hp.trans hP
  have s3 : μ.real (A n) ^ (1 - p / P) ≤ e n ^ (1 - p / P) :=
    Real.rpow_le_rpow measureReal_nonneg (he n le_rfl)
      (sub_nonneg.2 ((div_le_one hP0).2 hP.le))
  have s4 : 0 ≤ (∫ y, |g y| ^ P ∂μ) ^ (p / P) :=
    Real.rpow_nonneg (integral_nonneg fun y => Real.rpow_nonneg (abs_nonneg _) _) _
  have s5 := mul_le_mul_of_nonneg_left s3 s4
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  linarith

lemma l5_mono (H : ℕ) (dk : ℝ) (k : ℕ) {R e2 e2' t4 t4' : ℝ} (hR : 0 < R) (h2 : e2 ≤ e2')
    (h4 : t4 ≤ t4') : HermSpec.l5 H dk k R e2 t4 ≤ HermSpec.l5 H dk k R e2' t4' := by
  unfold HermSpec.l5
  gcongr

theorem l5tail_of (hL5 : HermSpec.L5) (h2 : HermSpec.M2Tail) (hM : HermSpec.MaxTail)
    (h4 : HermSpec.M4Tail) : HermSpec.L5Tail := by
  intro ι _ _ _ d U hU Ks R x θ L t4 τ hR hx hθ hL hτ
  have sub : {y : ι → ℝ | τ < |∑ k ∈ Ks, FrK d U 1 k y|} ⊆
      ({y | 2 * √(x / Fintype.card ι) + 2 * x / Fintype.card ι < |HermSpec.mq 2 y - 1|}
        ∪ {y | ∃ a, L < |y a|}) ∪ {y | (∀ a, |y a| ≤ L) ∧ t4 < HermSpec.mq 4 y} := by
    intro y hy
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_exists, not_and] at hn hy
    obtain ⟨⟨a, b⟩, c⟩ := hn
    have := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk =>
      (hL5 ι d U hU k (R k) y (hR k hk)).trans (l5_mono _ _ _ (hR k hk) a (c b)))
    linarith
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ?_)
  have := measureReal_union_le (μ := Graupel.Rejection.Abstract.gaussian ι)
    {y | 2 * √(x / Fintype.card ι) + 2 * x / Fintype.card ι < |HermSpec.mq 2 y - 1|}
    {y | ∃ a, L < |y a|}
  have a := h2 ι x hx
  have b := hM ι L hL
  have c := h4 ι θ L t4 hθ
  linarith

end Mldsa.LawG
