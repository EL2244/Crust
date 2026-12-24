import ExactSeeds.SlotBatch.Proof.Joined.KeyCountsGuess
import ExactSeeds.SlotBatch.Proof.Joined.Final
/-! Unforgeability with key generation on the engine, from the step to one key. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Common

theorem keysUnforgeable_of (hr : KeysReduce) : KeysUnforgeable := by
  intro H expandA Γ G S h C Q L k r B m n ε fits batches runs keeps names terms small W T B' each
  have u := unforgeable H expandA Γ G S.J h C Q L k (Suite.guess H C r B) n ε
    ⟨batches, runs, keysCounted H Γ G S C r B m n keeps, terms⟩ small
  have step (strong : Bool) := hr H expandA Γ G S C Q k r strong B m n fits runs keeps names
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
