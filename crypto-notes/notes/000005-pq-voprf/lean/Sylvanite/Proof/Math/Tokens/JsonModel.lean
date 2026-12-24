import Sylvanite.Spec.Math.Tokens.JsonModel
import Sylvanite.Spec.Tokens.Text
/-! Lemmas on `decodeBy`: when it returns a value and when it returns none. -/
namespace Sylvanite.Tok

theorem decodeBy_eq_some {α : Type} {P : α → Prop} {enc : α → Bytes}
    (inj : ∀ a a', P a → P a' → enc a = enc a' → a = a') {b : Bytes} {a : α} :
    decodeBy P enc b = some a ↔ P a ∧ b = enc a := by
  unfold decodeBy
  split_ifs with h
  · rw [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => inj _ _ h.choose_spec.1 e.1 (h.choose_spec.2.symm.trans e.2)⟩
  · exact ⟨nofun, fun e => absurd ⟨a, e⟩ h⟩

theorem decodeBy_eq_none {α : Type} {P : α → Prop} {enc : α → Bytes} {b : Bytes} :
    decodeBy P enc b = none ↔ ¬ ∃ a, P a ∧ b = enc a := by
  unfold decodeBy; split_ifs with h <;> simp [h]

theorem decodeBy_some {α : Type} {P : α → Prop} {enc : α → Bytes} {b : Bytes} {a : α}
    (h : decodeBy P enc b = some a) : P a ∧ b = enc a := by
  unfold decodeBy at h
  split_ifs at h with h'
  exact Option.some.inj h ▸ h'.choose_spec

end Sylvanite.Tok
