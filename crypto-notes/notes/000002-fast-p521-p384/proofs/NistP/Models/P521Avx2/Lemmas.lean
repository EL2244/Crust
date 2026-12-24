import NistP.Formulas.OverRep
import NistP.Formulas.Doubling.Repr
/-! # One point over two denominators -/
namespace NistP.Models.TwoFrames

variable {F : Type*} [Field F]

theorem jacX_lift {a b X Y Z t X' Z' : F} {P : Pt a b} (π : Rep.jac P X Y Z) (ν : t ≠ 0)
    (ω₀ : X' = X * t ^ 2) (ω₂ : Z' = Z * t) : Rep.jacX (P : Pt a b) X' Z' := by
  obtain ⟨_, _, h, hz, rfl, rfl⟩ := π
  exact ⟨_, _, h, ω₂ ▸ mul_ne_zero hz ν, by rw [ω₀, ω₂]; ring⟩

theorem jac_ratio {a b X Y Z t X' Y' : F} {P : Pt a b} (π : Rep.jac P X Y Z) (π' : Rep.jac P X' Y' (Z * t)) :
    X' = t ^ 2 * X ∧ Y' = t ^ 3 * Y := by
  obtain ⟨_, _, h, -, rfl, rfl⟩ := π
  obtain ⟨_, _, h', -, rfl, rfl⟩ := π'
  obtain ⟨rfl, rfl⟩ := h.unique h'
  exact ⟨by ring, by ring⟩

theorem jacX_ratio {a b X Y Z t X' : F} {P : Pt a b} (π : Rep.jac P X Y Z) (π' : Rep.jacX P X' (Z * t)) :
    X' = t ^ 2 * X := by
  obtain ⟨_, _, h, -, rfl, rfl⟩ := π
  obtain ⟨_, _, h', -, rfl⟩ := π'
  obtain ⟨rfl, -⟩ := h.unique h'
  ring

theorem jacLG_jacN {a b X N Z L G : F} {P : Pt a b} (π : Rep.jacLG P X N Z L G) : Rep.jacN (P : Pt a b) X N Z := by
  obtain ⟨_, _, h, hz, e, e', -⟩ := π; exact ⟨_, _, h, hz, e, e'⟩

end NistP.Models.TwoFrames
