import JointTest.Proof.NonceMix
import Common.Tools.LatticeSum
import Common.Tools.Given

/-! # Products of sums, integrals and mixtures over a finite index -/
noncomputable section
namespace Pingo.Scores.Proof
open MeasureTheory ProbabilityTheory Finset Classical Common JointTest JointTest.Proof
open scoped ENNReal
variable {ι X α β : Type} [Fintype ι] [MeasurableSpace X]

theorem tsum_fin_prod : ∀ (n : ℕ) (f : Fin n → β → ℝ≥0∞), ∑' x : Fin n → β, ∏ i, f i (x i) = ∏ i, ∑' b, f i b
  | 0, f => by simp
  | n + 1, f => by
    rw [← (Fin.consEquiv fun _ => β).tsum_eq, ENNReal.tsum_prod', Fin.prod_univ_succ, ← tsum_fin_prod n,
      ← ENNReal.tsum_mul_right]
    simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ENNReal.tsum_mul_left]

theorem tsum_pi_prod (f : ι → β → ℝ≥0∞) : ∑' x : ι → β, ∏ i, f i (x i) = ∏ i, ∑' b, f i b := by
  let e := Fintype.equivFin ι
  rw [← e.symm.prod_comp, ← tsum_fin_prod, ← (e.arrowCongr (Equiv.refl β)).tsum_eq]
  exact tsum_congr fun x => by rw [← e.symm.prod_comp]; rfl

theorem mean_indep_prod (p : ι → PMF β) (f : ι → β → ℝ≥0∞) :
    mean (indep p) (fun x => ∏ i, f i (x i)) = ∏ i, mean (p i) (f i) := by
  simp only [mean, indep_apply, ← prod_mul_distrib]
  exact tsum_pi_prod fun i b => p i b * f i b

theorem lintegral_pi_prod (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] {f : ι → X → ℝ≥0∞}
    (hf : ∀ i, Measurable (f i)) : ∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ = ∏ i, ∫⁻ x, f i x ∂μ i := by
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun univ (fun i (x : ι → X) => f i (x i))
    (iIndepFun_pi fun i => (hf i).aemeasurable) fun i => (hf i).comp (measurable_pi_apply i)]
  exact prod_congr rfl fun i _ => (measurePreserving_eval μ i).lintegral_comp (hf i)

theorem measurable_indep {k : ι → X → PMF β} (hk : ∀ i b, Measurable fun x => k i x b) (b : ι → β) :
    Measurable fun x : ι → X => indep (fun i => k i (x i)) b := by
  simp only [indep_apply]
  exact Finset.measurable_prod _ fun i _ => (hk i _).comp (measurable_pi_apply i)

/-- Independent mixtures are one mixture over independent draws. -/
theorem indep_mix [Inhabited β] [Countable β] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] {k : ι → X → PMF β}
    (hk : ∀ i b, Measurable fun x => k i x b) :
    indep (fun i => mix (μ i) (k i)) = mix (Measure.pi μ) fun x => indep fun i => k i (x i) := by
  ext b
  rw [mix_apply _ (measurable_indep hk), indep_apply]
  simp only [indep_apply, mix_apply _ (hk _)]
  exact (lintegral_pi_prod μ fun i => hk i _).symm

theorem indep_pure (a : ι → β) : indep (fun i => (pure (a i) : PMF β)) = pure a := by
  ext b
  rw [indep_apply]
  show ∏ i, PMF.pure (a i) (b i) = PMF.pure a b
  simp only [PMF.pure_apply, prod_boole, mem_univ, forall_true_left, funext_iff]

theorem pair_apply (p : PMF α) (k : α → PMF β) (a : α) (b : β) :
    (p.bind fun a => (k a).bind fun b => PMF.pure (a, b)) (a, b) = p a * k a b := by
  rw [PMF.bind_apply, tsum_eq_single a fun a' h => by simp [PMF.bind_apply, PMF.pure_apply, h.symm], PMF.bind_apply,
    tsum_eq_single b fun b' h => by simp [PMF.pure_apply, h.symm]]
  simp

theorem map_equiv_apply (e : α ≃ β) (r : PMF α) (b : β) : r.map e b = r (e.symm b) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a h => if_neg fun c => h (by simp [c]), if_pos (by simp)]

theorem map_fst_apply (p : PMF (α × β)) (a : α) : p.map Prod.fst a = ∑' b, p (a, b) := by
  rw [PMF.map_apply, ENNReal.tsum_prod', tsum_eq_single a fun a' h => by simp [h.symm]]
  simp

theorem map_left_apply {γ : Type} (p : PMF (α × β)) (f : α → γ) (c : γ) (b : β) :
    p.map (fun x => (f x.1, x.2)) (c, b) = ∑' a, if f a = c then p (a, b) else 0 := by
  rw [PMF.map_apply, ENNReal.tsum_prod']
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single b fun b' h => by simp [h.symm]]
  by_cases h : f a = c
  · simp [h]
  · simp [h, Ne.symm h]

theorem pi_le {ν ν' : ι → Measure X} [∀ i, IsProbabilityMeasure (ν i)] [∀ i, IsProbabilityMeasure (ν' i)] {k : ℝ}
    (h : ∀ i, ν i ≤ ENNReal.ofReal k • ν' i) : Measure.pi ν ≤ ENNReal.ofReal k ^ Fintype.card ι • Measure.pi ν' := by
  haveI : ∀ i, IsFiniteMeasure (ENNReal.ofReal k • ν' i) := fun i => Measure.smul_finite _ ENNReal.ofReal_ne_top
  have e : Measure.pi (fun i => ENNReal.ofReal k • ν' i) = ENNReal.ofReal k ^ Fintype.card ι • Measure.pi ν' :=
    Measure.pi_eq fun s _ => by simp [Measure.pi_pi, prod_mul_distrib]
  rw [← e]
  refine Measure.le_iff.2 fun s hs => ?_
  have : (Measure.pi ν).toOuterMeasure ≤ OuterMeasure.pi fun i => (ENNReal.ofReal k • ν' i).toOuterMeasure :=
    OuterMeasure.le_pi.2 fun t _ => (Measure.pi_pi ν t).trans_le (prod_le_prod' fun i _ => h i (t i))
  exact (this s).trans_eq (by rw [Measure.pi_def, toMeasure_apply _ _ hs])

end Pingo.Scores.Proof
