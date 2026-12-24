import MoulinMajority.Sealed.Adaptive.Moves.Statement
/-! # The claims on bytes, from the step to the process and the claims on the process -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making

theorem unforgeable_of (t : ToProcess) (r : Relays) (u : Moves.Unforgeable) : Unforgeable := fun G T K n M s A ev f c p => by
  intro _ _ _
  have k := (r G T K _).2.2 n M s A p
  exact ((t G T K f.1.1 ev).1 A).trans (add_le_add (u G (gear K G) _ _ _ s _ f (k.2.2 c) k.2.1) le_rfl)
theorem secret_of (t : ToProcess) (r : Relays) (u : Moves.Secret) : Secret := fun G T K n M s pre A ev f c p => by
  intro _ _ _
  have k := (r G T K _).2.2 n M s A p
  exact ((t G T K f.1.1 ev).2 A).trans (add_le_add (u G (gear K G) _ _ _ s pre _ f (k.2.2 c) k.2.1) le_rfl)
theorem oraclesPassed : OraclesPassed := fun _ _ _ _ _ => rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
