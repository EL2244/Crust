import NistP.Formulas.OverRep
/-! # A point with its tangent over a multiple of its denominator -/
namespace NistP.Link.Lemmas

variable {F : Type*} [Field F]

theorem jacL_scale {a b X N Z L X' N' u v c : F} {P : Pt a b} (π : Rep.jacL P X N Z L) (ω₀ : X' = X * u)
    (ω₁ : N' = N * v) (ω₂ : v = u * c) (ω₃ : u = c ^ 2) (ν : c ≠ 0) :
    Rep.jacL (P : Pt a b) X' N' (Z * c) (L * u ^ 2) := by
  obtain ⟨_, _, h, hz, rfl, rfl, rfl⟩ := π
  subst ω₃ ω₂
  exact ⟨_, _, h, mul_ne_zero hz ν, by rw [ω₀]; ring, by rw [ω₁]; ring, by rw [ω₀]; ring⟩

end NistP.Link.Lemmas
