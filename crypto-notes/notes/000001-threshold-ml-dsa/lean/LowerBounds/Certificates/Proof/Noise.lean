import LowerBounds.Certificates.Statement.Noise
/-! # Private noise: proofs -/
noncomputable section
namespace LowerBounds.Certificates
open Classical MeasureTheory ProbabilityTheory Finset

variable {ι E D : Type} [Fintype ι] [MeasurableSpace E] [MeasurableSpace D]

instance (ν : Measure E) [IsProbabilityMeasure ν] : IsProbabilityMeasure (samples ι ν) := by
  unfold samples; infer_instance

/-- The pair of public data and any one sample has the same distribution. -/
theorem pair_law (δ : Measure D) (ν : Measure E) [IsProbabilityMeasure δ] [IsProbabilityMeasure ν] (o : Option ι)
    {T : Set (D × E)} (hT : MeasurableSet T) :
    (δ.prod (samples ι ν)).real {u | (u.1, u.2 o) ∈ T} = (δ.prod ν).real T := by
  have : MeasurePreserving (Prod.map id fun ω : Option ι → E => ω o) (δ.prod (samples ι ν)) (δ.prod ν) :=
    (MeasurePreserving.id δ).prod (measurePreserving_eval (fun _ : Option ι => ν) o)
  exact this.measureReal_preimage hT.nullMeasurableSet

theorem sharedSample : SharedSample := by
  intro ι E D _ _ _ δ ν _ _ test hT ε h C
  have one : ∀ j, (δ.prod ν).real (test j) ≤ ε := fun j => by
    rw [← pair_law δ ν (some j) (hT j)]
    simpa [named, noise] using h j
  have : {u : D × (Option ι → E) | ∃ j ∈ C, (u.1, noise C u.2 j) ∈ test j} = ⋃ j ∈ C, {u | (u.1, u.2 none) ∈ test j} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
    exact exists_congr fun j => and_congr_right fun hj => by rw [noise, if_pos hj]
  rw [named, this]
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun j _ => by rw [pair_law δ ν none (hT j)]; exact one j

theorem summedVariance : SummedVariance := by
  intro ι E _ _ ν _ φ hφ C
  let c : Option ι → ℝ := fun o => o.elim C.card fun j => if j ∈ C then 0 else 1
  have e : (fun ω : Option ι → E => ∑ j, φ (noise C ω j)) = ∑ o, fun ω => (c o • φ) (ω o) := by
    funext ω
    simp only [Finset.sum_apply, Fintype.sum_option, c, Option.elim, Pi.smul_apply, smul_eq_mul, noise, apply_ite φ]
    rw [sum_ite, sum_const, filter_mem_eq_inter, univ_inter, nsmul_eq_mul, sum_filter]
    congr 1
    exact sum_congr rfl fun j _ => by by_cases h : j ∈ C <;> simp [h]
  rw [e, samples, variance_sum_pi fun o => hφ.const_smul (c o)]
  simp only [variance_smul, Fintype.sum_option, c, Option.elim]
  have : ∑ j : ι, (if j ∈ C then (0 : ℝ) else 1) ^ 2 * variance φ ν = ((Fintype.card ι : ℝ) - C.card) * variance φ ν := by
    rw [← sum_mul, ← sum_add_sum_compl C, sum_congr rfl fun j (hj : j ∈ C) => by rw [if_pos hj],
      sum_congr rfl fun j (hj : j ∈ Cᶜ) => by rw [if_neg (mem_compl.1 hj)]]
    simp [card_compl, Nat.cast_sub (card_le_univ C)]
  rw [this]; ring

theorem sharedIsWorst : SharedIsWorst := by
  intro ι Ω _ μ _ X C v h
  have e : (fun ω => ∑ j ∈ C, X j ω) = ∑ j ∈ C, X j := by funext ω; simp
  rw [e, variance_sum' fun j hj => (h j hj).1]
  have : ∀ i ∈ C, ∀ j ∈ C, covariance (X i) (X j) μ ≤ v := fun i hi j hj => by
    have a := variance_nonneg (X i - X j) μ
    rw [variance_sub (h i hi).1 (h j hj).1, (h i hi).2, (h j hj).2] at a
    linarith
  calc _ ≤ ∑ _i ∈ C, ∑ _j ∈ C, v := sum_le_sum fun i hi => sum_le_sum fun j hj => this i hi j hj
    _ = _ := by simp [sq, mul_assoc]

theorem growth17 : Growth17 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

end LowerBounds.Certificates
