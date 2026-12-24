import LowerBounds.Copies.Pooled.Statement
import LowerBounds.Copies.Proof.Budget
/-! # The pooled count: proofs -/
noncomputable section
namespace LowerBounds.Copies.Pooled
open Classical Finset Common LowerBounds.Leak
open scoped ENNReal

theorem sure_holds : Sure := by
  intro Ω K ι W St In Out _ ℓ n S π A quiet X
  simp only [← S.together_answers π A quiet n, PMF.toOuterMeasure_map_apply]
  refine le_trans (MeasureTheory.measure_mono fun z hz => ?_) (MeasureTheory.measure_iUnion_fintype_le _ _)
  by_contra hc
  simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_ofPred_eq, not_exists, not_lt] at hc
  exact absurd ((sum_le_sum fun i _ => hc i).trans (S.sum_answers z.2).le) (not_le.2 hz)

theorem mean_holds : Mean := by
  intro Ω K ι W St In Out _ ℓ n Q c S π A quiet h
  have h0 : (S.together π A n).toOuterMeasure {z | Q ≤ (samples z.2).length} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    exact fun z hz hQ => absurd (h z hz) (not_lt.2 hQ)
  simpa only [h0, mul_zero, add_zero] using S.mean_le π A quiet n Q c

theorem meanBut_holds : MeanBut := fun _ _ _ _ _ _ _ _ _ n Q c S π A quiet => S.mean_le π A quiet n Q c

end LowerBounds.Copies.Pooled
