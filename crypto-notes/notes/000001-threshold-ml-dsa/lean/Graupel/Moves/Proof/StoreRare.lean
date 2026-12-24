import Graupel.Moves.Proof.StorePlan
/-! # Across resharing: the rare events on the stores but the guess -/
namespace Graupel.Reshare.Moves
variable {L : Line} {CT : Type} (l : List (Mark L CT)) (e : Mark L CT)
/-- The rare events of the classical plan but the guess. -/
def Steady.Rare : Prop := (∃ c a b k k' x, e.Uses (.capsule c a b) k x ∧ .event (.wrapped c k' a b true) ∈ l ∧ k' ≠ k) ∨
  (∃ c k a b k' a' b', e = .event (.wrapped c k a b true) ∧ (.event (.wrapped c k' a' b' true) ∈ l ∨ .opened b c ∈ l)) ∨
  (∃ h x, e = .passed h x ∧ .told h x ∉ l) ∨ (∃ u, e = .drew u ∧ .drew u ∈ l) ∨
  (¬ Clash l e ∧ ∃ h h' k x, e.Claims h k x ∧ h' ≠ h ∧ ∃ e' ∈ l, e'.Claims h' k x) ∨ e = .zero
theorem Steady.never_rare {l : List (Mark L CT)} (h : ¬ Ever l Lucky) : ¬ Ever l Rare := fun ⟨e, t, s, r⟩ => h ⟨e, t, s, .inr r⟩
end Graupel.Reshare.Moves
