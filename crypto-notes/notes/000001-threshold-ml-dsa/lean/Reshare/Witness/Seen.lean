import Reshare.Witness.Shift
/-! # The claim on secrecy speaks of transcripts that occur -/
namespace Reshare.Shift.Witness
/-- A transcript of the reader within the bound meets the premise of the claim and occurs under each secret. A reader with
one place more sees a transcript that occurs under one secret alone. -/
def Seen : Prop := (∀ ω, let τ := transcript within (view plan 0 ω) 2
    (∀ k, (exposed plan τ k).card ≤ plan.degree k) ∧ ∀ s, 0 < count plan s within 2 τ) ∧
  let τ := transcript beyond (view plan 0 0) 2
  count plan 0 beyond 2 τ ≠ count plan 1 beyond 2 τ
theorem seen : Seen := by
  refine ⟨fun ω => ⟨within_bound _, fun s => ?_⟩, counts_differ⟩
  rw [hides _ _ plan within 2 _ (within_bound _) s 0]
  unfold count
  exact Finset.card_pos.2 ⟨ω, by simp⟩
end Reshare.Shift.Witness
