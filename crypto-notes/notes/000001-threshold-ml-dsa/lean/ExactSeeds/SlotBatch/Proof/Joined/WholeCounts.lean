import ExactSeeds.SlotBatch.Proof.Joined.WholeCountsOne
/-! Unforgeability of the whole protocol, from the step to one key. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Common

theorem wholeUnforgeable_of (hr : WholeReduces) (hu : Unforgeable) : WholeUnforgeable := by
  intro H expandA Γ G S h Y P T F W C Q L k r q apart δ η ε B m n ok fits batches runs reads keeps names price terms small
    V U B' each
  have u := hu H expandA Γ G S.J h C Q L k (Suite.toOne Y T F W H C r B) n ε
    ⟨batches, runs, wholeCounted H Γ G S Y P T F W C r q B m n keeps, terms⟩ small
  have step (strong : Bool) :=
    hr H expandA Γ G S Y P T F W C Q k r q apart δ η strong B m n ok fits batches runs reads keeps names price
  have pos : (0 : ℝ) ≤ r + 1 := by positivity
  refine ⟨(step false).trans ?_, (step true).trans ?_, u.2.2⟩
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ pos)
    have := u.1
    simp only [each]
    linarith
  · refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ pos)
    have := u.2.1
    simp only [each]
    linarith
end ExactSeeds.SlotBatch.Joined.Proof
