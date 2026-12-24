import Adaptive.Records.Statement.Static
import Adaptive.Records.Witness.Link
/-! # The small link under static corruption -/
namespace Adaptive.Records.Witness
/-- The small machine has no fall, so its set of fallen parties is fixed and its one pair is hidden. An honest run meets
the premises, and a ciphertext that shows its secret needs the term of the KEM. If an end is named as fallen, the pair has
no such term. -/
def Fixed : Prop := (∀ s p, (toy took).fell s p ↔ p ∈ (∅ : Set Bool)) ∧ (small sign).hidden ∅ = {()} ∧
  (small sign).hidden {true} = ∅ ∧ Borne ∧ Opened
theorem fixed : Fixed := ⟨fun _ _ => .rfl, by simp [Link.hidden], by simp [Link.hidden], borne, opened⟩
end Adaptive.Records.Witness
