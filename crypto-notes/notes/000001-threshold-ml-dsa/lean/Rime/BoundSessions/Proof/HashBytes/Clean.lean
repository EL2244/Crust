import Rime.BoundSessions.Proof.HashBytes.OrderBase
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire)
end Rime.BoundSessions.Encoding
noncomputable section
namespace Rime.BoundSessions.Whole
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Encoding
theorem plainly_of {G : Setting} {l : List (Note G)} (h : ∀ ct pts, .answer ct pts ∉ l) : Plainly l := fun ct pts e => (h ct pts e).elim
theorem plainly_give {G : Setting} {ct pts} (h : ∀ x ∈ pts, ¬ Headed (Prod.snd x)) : Plainly [(.answer ct pts : Note G)] := fun _ _ e => by
  obtain ⟨-, rfl⟩ := Note.answer.inj (List.mem_singleton.1 e); exact h

end Rime.BoundSessions.Whole
