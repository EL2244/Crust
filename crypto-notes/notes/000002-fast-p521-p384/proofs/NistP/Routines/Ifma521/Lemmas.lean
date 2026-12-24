import NistP.Models.Link.Lemmas
/-! # Facts about coordinates, in the shape from which rules are generated -/
namespace NistP.Link.Lemmas

variable {F : Type*} [Field F]

theorem jacUVF_turn {a b X N Z U V W : F} {P : Pt a b} (π : Rep.jacUVF P X N Z U V W) :
    Rep.jacUVF (-P : Pt a b) X N (-Z) U V W ∧ Rep.jacN (-P : Pt a b) X N (-Z) := by
  obtain ⟨_, _, h, hz, rfl, rfl, e⟩ := π
  exact ⟨⟨_, _, h.neg, neg_ne_zero.2 hz, by ring, by ring, by linear_combination e⟩, ⟨_, _, h.neg, neg_ne_zero.2 hz, by ring, by ring⟩⟩

theorem jacN_hom (h₂ : (2 : F) ≠ 0) {a b X N Z x z : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ω₀ : x = 2 * (X * Z)) (ω₁ : z = 2 * (Z ^ 2 * Z)) :
    Rep.hom (P : Pt a b) x N z := by
  obtain ⟨u, w, h, hz, rfl, rfl⟩ := π
  subst ω₀ ω₁
  exact ⟨u, w, h, mul_ne_zero h₂ (mul_ne_zero (pow_ne_zero _ hz) hz), by ring, by ring⟩

theorem jacN_doubled (h₂ : (2 : F) ≠ 0) {a b X N Z x y z : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ω₀ : x = 4 * X) (ω₁ : y = 4 * N) (ω₂ : z = 2 * Z) :
    Rep.jac (P : Pt a b) x y z ∧ Rep.jac (-P : Pt a b) x y (-z) := by
  obtain ⟨u, w, h, hz, rfl, rfl⟩ := π
  subst ω₀ ω₁ ω₂
  exact ⟨⟨u, w, h, mul_ne_zero h₂ hz, by ring, by ring⟩, ⟨_, _, h.neg, neg_ne_zero.2 (mul_ne_zero h₂ hz), by ring, by ring⟩⟩

end NistP.Link.Lemmas
