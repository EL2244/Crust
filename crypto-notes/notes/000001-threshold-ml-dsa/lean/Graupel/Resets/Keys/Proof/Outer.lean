import Graupel.Resets.Keys.Proof.OuterDrawn
import Graupel.Resets.Keys.Proof.OuterKeys
import Graupel.Resets.Keys.Proof.OuterMarks
/-! # Graupel under copies, after influenced keys: from the real game to the game on random functions with its checks -/
namespace Graupel.Resets.After
open Events
theorem outer : Outer := fun S E F T N C A q M _ _ _ b rel => by
  intro n
  let k := rule F C rel
  have s₁ := event_split S F T N C k A (P := fun r => r.2.1) (P₁ := fun r => r.2.1 ∧ Apart F r.1.2.notes.hashed ∧
    r.1.2.notes.Binding ∧ r.1.2.notes.Distinct ∧ r.2.2.1 ∉ r.2.2.2) (P₂ := fun r => ¬ Apart F r.1.2.notes.hashed ∨
    ¬ r.1.2.notes.Binding ∨ (r.2.1 ∧ ¬ r.1.2.notes.Distinct) ∨ r.2.2.1 ∈ r.2.2.2) fun r h => by tauto
  have s₂ := event_split S F T N C k A (P := fun r => ¬ Apart F r.1.2.notes.hashed ∨
    ¬ r.1.2.notes.Binding ∨ (r.2.1 ∧ ¬ r.1.2.notes.Distinct) ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  have s₃ := event_split S F T N C k A (P := fun r =>
    ¬ r.1.2.notes.Binding ∨ (r.2.1 ∧ ¬ r.1.2.notes.Distinct) ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  have s₄ := event_split S F T N C k A (P := fun r => (r.2.1 ∧ ¬ r.1.2.notes.Distinct) ∨ r.2.2.1 ∈ r.2.2.2) fun r h => h
  rw [checked_eq] at s₁
  have := forge_le S F T N C rel A
  have := collision_le S F T N C k A
  have := distinct_le S F T N C k A
  have : _ ≤ n * (n - 1) / 2 / 2 ^ 512 := binding_le S F T N C k A q M b
  have : _ ≤ n * (n - 1) / 2 / 2 ^ 512 := twin_le S F T N C k A q M b
  generalize (1 / 2 ^ 257 : ℝ) = e at *
  generalize (n * (n - 1) / 2 / 2 ^ 512 : ℝ) = e' at *
  linarith
end Graupel.Resets.After
