import NistP.Formulas.OverRep
import NistP.Formulas.Doubling.Repr
/-! # Changes of coordinate system, in the shape from which rules are generated -/
namespace NistP.Link.Lemmas

variable {F : Type*} [Field F]

theorem jacN_xnzz {a b X N Z X' N' ZZ ZZZ : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ν : ZZ ≠ 0)
    (ω₀ : X' * Z ^ 2 = X * ZZ) (ω₁ : N' * Z ^ 3 = N * ZZZ) (ω₂ : ZZ ^ 3 = ZZZ ^ 2) :
    Rep.xnzz (P : Pt a b) X' N' ZZ ZZZ := by
  obtain ⟨_, _, h, hz, rfl, rfl⟩ := π
  exact ⟨_, _, h, ν, ω₂, mul_right_cancel₀ (pow_ne_zero 2 hz) (by rw [ω₀]; ring),
    mul_right_cancel₀ (pow_ne_zero 3 hz) (by rw [ω₁]; ring)⟩

theorem planeEta_plane {a b e t s eta k : F} {P : Pt a b} (π : Rep.planeEta P e t s eta k) :
    Rep.plane (P : Pt a b) e t s k := by
  obtain ⟨_, _, h, h0, h1, h2, h3, -⟩ := π
  exact ⟨_, _, h, h0, h1, h2, h3⟩

end NistP.Link.Lemmas
