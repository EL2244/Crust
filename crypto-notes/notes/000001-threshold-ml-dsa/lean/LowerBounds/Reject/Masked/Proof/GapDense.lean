import LowerBounds.Reject.Masked.Proof.Normal
/-! # Exponentials of linear forms span a dense subspace -/
noncomputable section
namespace LowerBounds.Reject.Masked.Gap
open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal InnerProductSpace

variable {α : Type} [Fintype α]

theorem integrable_exp (a : Euc α) : Integrable (fun x => exp ⟪a, x⟫_ℝ) (normal α) := by
  have := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖a‖ ^ 2).toNNReal) 1
  rw [← map_inner a, integrable_map_measure (by fun_prop) (by fun_prop)] at this
  simpa [Function.comp_def] using this

theorem integral_exp (a : Euc α) : ∫ x, exp ⟪a, x⟫_ℝ ∂normal α = exp (‖a‖ ^ 2 / 2) := by
  simpa [mgf, Real.coe_toNNReal _ (sq_nonneg ‖a‖)] using mgf_gaussianReal ⟨by fun_prop, map_inner a⟩ 1

theorem memLp_exp (a : Euc α) : MemLp (fun x => exp ⟪a, x⟫_ℝ) 2 (normal α) := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrable_exp (a + a)).congr (ae_of_all _ fun x => ?_)
  simp only [inner_add_left, exp_add, sq]

/-- Finite measures with the same finite means of all exponentials are equal. -/
theorem ext_of_exp {μ ν : Measure (Euc α)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hi : ∀ a : Euc α, Integrable (fun x => exp ⟪a, x⟫_ℝ) μ)
    (h : ∀ a : Euc α, ∫ x, exp ⟪a, x⟫_ℝ ∂μ = ∫ x, exp ⟪a, x⟫_ℝ ∂ν) : μ = ν := by
  refine Measure.ext_of_charFun (funext fun a => ?_)
  have hm : mgf (fun x => ⟪a, x⟫_ℝ) μ = mgf (fun x => ⟪a, x⟫_ℝ) ν := funext fun t => by
    simpa only [mgf, real_inner_smul_left] using h (t • a)
  have h0 : μ = 0 ↔ ν = 0 := by
    have := h 0
    simp only [inner_zero_left, exp_zero, integral_const, smul_eq_mul, mul_one] at this
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff, this, measureReal_eq_zero_iff]
  have hs : integrableExpSet (fun x => ⟪a, x⟫_ℝ) μ = Set.univ := Set.eq_univ_of_forall fun t => by
    simpa only [integrableExpSet, Set.mem_ofPred_eq, real_inner_smul_left] using hi (t • a)
  have := eqOn_complexMGF_of_mgf' hm h0 (x := Complex.I) (by simp [hs])
  simpa only [complexMGF, charFun_apply, real_inner_comm a, mul_comm Complex.I] using this

/-- A square integrable function that is orthogonal to all exponentials vanishes. -/
theorem ae_zero_of_exp {f : Euc α → ℝ} (hm : Measurable f) (hf : MemLp f 2 (normal α))
    (h : ∀ a : Euc α, ∫ x, exp ⟪a, x⟫_ℝ * f x ∂normal α = 0) : f =ᵐ[normal α] 0 := by
  have part : ∀ {g : Euc α → ℝ}, Measurable g → MemLp g 2 (normal α) →
      IsFiniteMeasure ((normal α).withDensity fun x => ENNReal.ofReal (g x)) ∧ ∀ a : Euc α,
      Integrable (fun x => exp ⟪a, x⟫_ℝ * max (g x) 0) (normal α) ∧
      Integrable (fun x => exp ⟪a, x⟫_ℝ) ((normal α).withDensity fun x => ENNReal.ofReal (g x)) ∧
      ∫ x, exp ⟪a, x⟫_ℝ ∂(normal α).withDensity (fun x => ENNReal.ofReal (g x)) =
        ∫ x, exp ⟪a, x⟫_ℝ * max (g x) 0 ∂normal α := fun {g} hg h2 => by
    refine ⟨isFiniteMeasure_withDensity_ofReal (h2.integrable one_le_two).2, fun a => ?_⟩
    have hi : Integrable (fun x => exp ⟪a, x⟫_ℝ * max (g x) 0) (normal α) := (memLp_exp a).integrable_mul h2.pos_part
    refine ⟨hi, ?_, ?_⟩
    · rw [integrable_withDensity_iff hg.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simpa only [ENNReal.toReal_ofReal'] using hi
    · rw [integral_withDensity_eq_integral_toReal_smul hg.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      simp only [ENNReal.toReal_ofReal', smul_eq_mul, mul_comm]
  obtain ⟨f1, p1⟩ := part hm hf
  obtain ⟨f2, p2⟩ := part hm.neg hf.neg
  have e := ext_of_exp (ν := (normal α).withDensity fun x => ENNReal.ofReal ((-f) x)) (fun a => (p1 a).2.1) fun a => by
    rw [(p1 a).2.2, (p2 a).2.2, ← sub_eq_zero, ← integral_sub (p1 a).1 (p2 a).1]
    refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (h a)
    simp only [← mul_sub, Pi.neg_apply, max_zero_sub_max_neg_zero_eq_self]
  rw [withDensity_eq_iff_of_sigmaFinite hm.ennreal_ofReal.aemeasurable hm.neg.ennreal_ofReal.aemeasurable] at e
  filter_upwards [e] with x hx
  rcases le_total (f x) 0 with h0 | h0
  · rw [ENNReal.ofReal_of_nonpos h0, eq_comm, ENNReal.ofReal_eq_zero] at hx
    exact le_antisymm h0 (neg_nonpos.1 hx)
  · rw [Pi.neg_apply, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h0), ENNReal.ofReal_eq_zero] at hx
    exact le_antisymm hx h0

/-- The exponential of a form, as a square integrable function. -/
def expLp (a : Euc α) : Lp ℝ 2 (normal α) := (memLp_exp a).toLp

theorem dense_exp : Dense (Submodule.span ℝ (Set.range (expLp (α := α))) : Set (Lp ℝ 2 (normal α))) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff, eq_bot_iff]
  intro F hF
  have hm := (Lp.stronglyMeasurable F).measurable
  refine Lp.ext ((ae_zero_of_exp hm (Lp.memLp F) fun a => ?_).trans (Lp.coeFn_zero _ _ _).symm)
  rw [← (Submodule.mem_orthogonal _ _).1 hF (expLp a) (Submodule.subset_span ⟨a, rfl⟩), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_exp a).coeFn_toLp] with x hx
  simp only [expLp, hx, RCLike.inner_apply, conj_trivial, mul_comm]

end LowerBounds.Reject.Masked.Gap
