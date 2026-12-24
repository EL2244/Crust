import NistP.Models.Link.Lemmas
/-! # The two ends of the join, in the shape from which rules are generated -/
namespace NistP.Link.Lemmas

variable {F : Type*} [Field F]

theorem jacN_begun {a b X N Z : F} {P : Pt a b} (π : Rep.jacN P X N Z) : Rep.xnzz (P : Pt a b) X N (Z ^ 2) (Z ^ 3) := by
  obtain ⟨u, w, h, hz, rfl, rfl⟩ := π
  exact ⟨u, w, h, pow_ne_zero _ hz, by ring, rfl, rfl⟩

theorem xnzz_ended (h₂ : (2 : F) ≠ 0) {a b X N z e c x y w : F} {P : Pt a b} (π : Rep.xnzz P X N (z * c ^ 2) (e * c ^ 3))
    (ω₀ : x = 2 * X * (e * c)) (ω₁ : y = N * z) (ω₂ : w = 2 * (e * c) * (z * c ^ 2)) : Rep.hom (P : Pt a b) x y w := by
  obtain ⟨u, v, h, hz, k, rfl, rfl⟩ := π
  subst ω₀ ω₁ ω₂
  have hc : c ≠ 0 := fun h => hz (by rw [h]; ring)
  have he : e ≠ 0 := fun h => pow_ne_zero 3 hz (by rw [k, h]; ring)
  exact ⟨u, v, h, mul_ne_zero (mul_ne_zero h₂ (mul_ne_zero he hc)) hz, by ring, by ring⟩

end NistP.Link.Lemmas
