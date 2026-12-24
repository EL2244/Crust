import LowerBounds.Trapdoor.Retrieval.Proof.Pads
/-! # The theorem on private information retrieval -/
namespace LowerBounds.Trapdoor.Retrieval

theorem retrieval (u : ℕ) : Claim u := claim u
theorem size (u : ℕ) : SizeClaim u :=
  ⟨fun _ _ _ _ _ _ => by simp, by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; congr 1⟩

end LowerBounds.Trapdoor.Retrieval
