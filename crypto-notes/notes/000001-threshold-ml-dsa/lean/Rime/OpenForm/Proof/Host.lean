import Rime.OpenForm.Statement
/-! # The open form: an oracle call is one call -/
namespace Rime.OpenForm
theorem host : Host := by
  intro ℓ W w k least c o
  cases o with
  | inl p => exact ⟨.inl p, fun r => r, fun _ => rfl⟩
  | inr y => exact ⟨.inr (.o y), fun r => Whole.shown (Whole.codeOpen w) false y r, fun _ => rfl⟩
end Rime.OpenForm
