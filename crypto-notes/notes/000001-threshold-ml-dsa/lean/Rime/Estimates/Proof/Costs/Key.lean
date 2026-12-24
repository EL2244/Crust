import Rime.Estimates.Proof.Costs.Tool
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Common
variable {α : Type}
theorem spends_every {Q Z₀ Z₁ : Type} {R : Q → Type} {V₀ : Z₀ → Type} {V₁ : Z₁ → Type} {o : Q → Bool} {p : Prog (Q ⊕ Z₁) (Two R V₁) α}
    {n : ℕ} {P : α → ℕ → Prop} (u : Law.Spends (every o) p n P) : Law.Spends (every o) (right (V₀ := V₀) p) n P :=
  spends_right (by rw [low_every]; exact u)

end Rime.Estimates.Costs
