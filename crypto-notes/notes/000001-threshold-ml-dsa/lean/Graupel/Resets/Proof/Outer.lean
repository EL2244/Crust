import Graupel.Resets.Proof.OuterDrawn
import Graupel.Resets.Proof.OuterKeys
import Graupel.Resets.Proof.OuterMarks
/-! # Graupel under copies: from the real game to the game on random functions with its checks -/
namespace Graupel.Resets
open Upper
theorem outer : Outer := fun E F T N C A q M _ _ _ b k => by
  intro n
  have s₁ := event_split F T N C k A (P := fun r => r.2.1) (P₁ := fun r => r.2.1 ∧ Apart F r.1.2.notes.hashed ∧
    r.1.2.notes.Binding ∧ r.1.2.notes.Distinct ∧ r.2.2.1 ∉ r.2.2.2) (P₂ := fun r => ¬ Apart F r.1.2.notes.hashed ∨
    ¬ r.1.2.notes.Binding ∨ (r.2.1 ∧ ¬ r.1.2.notes.Distinct) ∨ r.2.2.1 ∈ r.2.2.2) fun r h => by tauto
  have s₂ := event_split F T N C k A (P := fun r => ¬ Apart F r.1.2.notes.hashed ∨
    ¬ r.1.2.notes.Binding ∨ (r.2.1 ∧ ¬ r.1.2.notes.Distinct) ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  have s₃ := event_split F T N C k A (P := fun r =>
    ¬ r.1.2.notes.Binding ∨ (r.2.1 ∧ ¬ r.1.2.notes.Distinct) ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  have s₄ := event_split F T N C k A (P := fun r => (r.2.1 ∧ ¬ r.1.2.notes.Distinct) ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  rw [checked_eq] at s₁
  have := forge_le F T N C k A
  have := collision_le F T N C k A
  have := distinct_le F T N C k A
  have : _ ≤ n * (n - 1) / 2 / 2 ^ 512 := binding_le F T N C k A q M b
  have : _ ≤ n * (n - 1) / 2 / 2 ^ 512 := twin_le F T N C k A q M b
  generalize (1 / 2 ^ 257 : ℝ) = e at *
  generalize (n * (n - 1) / 2 / 2 ^ 512 : ℝ) = e' at *
  linarith
end Graupel.Resets
