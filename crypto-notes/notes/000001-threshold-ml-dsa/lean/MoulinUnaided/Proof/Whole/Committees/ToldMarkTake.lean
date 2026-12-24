import MoulinUnaided.Whole.Register
noncomputable section
namespace MoulinUnaided.Whole.Committees.Register
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise.OnHosts (Up)
open Common (Layer Game Nothing)
variable {G : Setup} {α β σ₀ Q Z : Type} {R : Q → Type} {n : ℕ} (k : Kit G) (Φ : Family G n R α σ₀)

theorem taking_host (x s) : (∃ a, (registering (β := β) k Φ).host x s = pure a) ∨
    ∃ y f, (Up.isOra y → isOra k Φ x) ∧ (registering (β := β) k Φ).host x s = f <$> call (Sum.inl y) := by
  rcases x with b | x
  · simp only [registering]
    split
    · refine .inr ⟨_, _, ?_, rfl⟩; nofun
    · exact .inl ⟨_, rfl⟩
  · cases x with
    | go x e =>
      obtain ⟨n, _ | y⟩ := x
      · refine .inr ⟨_, _, ?_, rfl⟩; exact id
      cases y <;> simp only [registering] <;> (try split) <;> first | exact .inl ⟨_, rfl⟩ | (refine .inr ⟨_, _, ?_, rfl⟩; exact id)
    | _ => first | exact .inl ⟨_, rfl⟩ | (refine .inr ⟨_, _, ?_, rfl⟩; exact id)
end MoulinUnaided.Whole.Committees.Register
