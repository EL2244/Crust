import NistP.Formulas.OverRep
import NistP.Formulas.Doubling.Repr
/-! # Small facts about coordinate systems, in the shape from which rules are generated -/
namespace NistP.Link.Lemmas

variable {F : Type*} [Field F]

theorem jac_neg {a b X Y Z : F} {P : Pt a b} (π : Rep.jac P X (-Y) Z) : Rep.jac (-P : Pt a b) X Y Z := by
  obtain ⟨_, _, h, hz, rfl, e⟩ := π; exact ⟨_, _, h.neg, hz, rfl, by linear_combination -e⟩

theorem jacN_neg {a b X N Z : F} {P : Pt a b} (π : Rep.jacN P X (-N) Z) : Rep.jacN (-P : Pt a b) X N Z := by
  obtain ⟨_, _, h, hz, rfl, e⟩ := π; exact ⟨_, _, h.neg, hz, rfl, by linear_combination -e⟩

theorem aff_jac {a b x y : F} {P : Pt a b} (π : Rep.aff P x y) : Rep.jac (P : Pt a b) x y 1 := by
  obtain ⟨_, _, h, rfl, rfl⟩ := π; exact ⟨_, _, h, one_ne_zero, by ring, by ring⟩

theorem aff_jacN {a b x y : F} {P : Pt a b} (π : Rep.aff P x y) : Rep.jacN (P : Pt a b) x (2 * y) 1 := by
  obtain ⟨_, _, h, rfl, rfl⟩ := π; exact ⟨_, _, h, one_ne_zero, by ring, by ring⟩

theorem aff_affN {a b x y : F} {P : Pt a b} (π : Rep.aff P x y) : Rep.affN (P : Pt a b) x (2 * y) := by
  obtain ⟨_, _, h, rfl, rfl⟩ := π; exact ⟨_, _, h, rfl, rfl⟩

theorem jac_jacN {a b X Y Z : F} {P : Pt a b} (π : Rep.jac P X Y Z) : Rep.jacN (P : Pt a b) X (2 * Y) Z := by
  obtain ⟨_, _, h, hz, rfl, rfl⟩ := π; exact ⟨_, _, h, hz, rfl, by ring⟩

theorem jacN_jac (h₂ : (2 : F) ≠ 0) {a b X Y Z : F} {P : Pt a b} (π : Rep.jacN P X (2 * Y) Z) :
    Rep.jac (P : Pt a b) X Y Z := π.over.1.jac h₂ π.over.2

theorem jacL_jacN {a b X N Z L : F} {P : Pt a b} (π : Rep.jacL P X N Z L) : Rep.jacN (P : Pt a b) X N Z := by
  obtain ⟨_, _, h, hz, e, e', -⟩ := π; exact ⟨_, _, h, hz, e, e'⟩

theorem jacUVF_jacN {a b X N Z U V W : F} {P : Pt a b} (π : Rep.jacUVF P X N Z U V W) :
    Rep.jacN (P : Pt a b) X N Z := by
  obtain ⟨_, _, h, hz, e, e', -⟩ := π; exact ⟨_, _, h, hz, e, e'⟩

theorem jacN_jacL {a b X N Z L : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ω : L = 3 * X ^ 2 + a * Z ^ 4) :
    Rep.jacL (P : Pt a b) X N Z L := by
  obtain ⟨_, _, h, hz, e, e'⟩ := π; exact ⟨_, _, h, hz, e, e', ω⟩

theorem jacN_jacUVF {a b X N Z U V W : F} {P : Pt a b} (π : Rep.jacN P X N Z)
    (ω : U * V - W + N ^ 2 = 3 * X ^ 2 + a * Z ^ 4) : Rep.jacUVF (P : Pt a b) X N Z U V W := by
  obtain ⟨_, _, h, hz, e, e'⟩ := π; exact ⟨_, _, h, hz, e, e', ω⟩

theorem jac_nz {a b X Y Z : F} {P : Pt a b} (π : Rep.jac P X Y Z) : Z ≠ 0 := π.over.2

theorem jacN_nz {a b X N Z : F} {P : Pt a b} (π : Rep.jacN P X N Z) : Z ≠ 0 := π.over.2

theorem nz_left {u v : F} (ν : u * v ≠ 0) : u ≠ 0 := left_ne_zero_of_mul ν

/-- The same point with other names of the coordinates. -/
theorem jac_same {a b X Y Z X' Y' Z' : F} {P : Pt a b} (π : Rep.jac P X Y Z) (ω₀ : X' = X) (ω₁ : Y' = Y)
    (ω₂ : Z' = Z) : Rep.jac (P : Pt a b) X' Y' Z' := by subst ω₀ ω₁ ω₂; exact π

theorem jac_lift {a b X Y Z t X' Y' Z' : F} {P : Pt a b} (π : Rep.jac P X Y Z) (ν : t ≠ 0)
    (ω₀ : X' = X * t ^ 2) (ω₁ : Y' = Y * t ^ 3) (ω₂ : Z' = Z * t) : Rep.jac (P : Pt a b) X' Y' Z' := by
  obtain ⟨_, _, h, hz, rfl, rfl⟩ := π
  exact ⟨_, _, h, ω₂ ▸ mul_ne_zero hz ν, by rw [ω₀, ω₂]; ring, by rw [ω₁, ω₂]; ring⟩

theorem jacN_lift {a b X N Z t X' N' Z' : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ν : t ≠ 0)
    (ω₀ : X' = X * t ^ 2) (ω₁ : N' = N * t ^ 3) (ω₂ : Z' = Z * t) : Rep.jacN (P : Pt a b) X' N' Z' :=
  (π.over.1.lift t ω₂ ω₀ ω₁).jacN (ω₂ ▸ mul_ne_zero π.over.2 ν)

/-- The point over the denominator of another point. -/
theorem jacN_reframe (h₂ : (2 : F) ≠ 0) {a b X N Z X' N' Z' X₂ N₂ : F} {P Q : Pt a b} (π : Rep.jacN P X N Z)
    (π₂ : Rep.jacN Q X₂ N₂ Z') (ω₀ : X' * Z ^ 2 = X * Z' ^ 2) (ω₁ : N' * Z ^ 3 = N * Z' ^ 3) :
    Rep.jacN (P : Pt a b) X' N' Z' := by
  obtain ⟨_, _, h, hz, rfl, rfl⟩ := π
  exact ⟨_, _, h, π₂.over.2, mul_right_cancel₀ (pow_ne_zero 2 hz) (by rw [ω₀]; ring),
    mul_right_cancel₀ (pow_ne_zero 3 hz) (by rw [ω₁]; ring)⟩

theorem jacN_xyzz (h₂ : (2 : F) ≠ 0) {a b X N Z X' Y' ZZ ZZZ : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ν : ZZ ≠ 0)
    (ω₀ : X' * Z ^ 2 = X * ZZ) (ω₁ : 2 * (Y' * Z ^ 3) = N * ZZZ) (ω₂ : ZZ ^ 3 = ZZZ ^ 2) :
    Rep.xyzz (P : Pt a b) X' Y' ZZ ZZZ := by
  obtain ⟨_, _, h, hz, rfl, rfl⟩ := π
  exact ⟨_, _, h, ν, ω₂, mul_right_cancel₀ (pow_ne_zero 2 hz) (by rw [ω₀]; ring),
    mul_left_cancel₀ h₂ (mul_right_cancel₀ (pow_ne_zero 3 hz) (by linear_combination ω₁))⟩

/-- The point over another denominator. -/
theorem jacN_over {a b X N Z X' N' Z' : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ν : Z' ≠ 0)
    (ω₀ : X' * Z ^ 2 = X * Z' ^ 2) (ω₁ : N' * Z ^ 3 = N * Z' ^ 3) : Rep.jacN (P : Pt a b) X' N' Z' := by
  obtain ⟨_, _, h, hz, rfl, rfl⟩ := π
  exact ⟨_, _, h, ν, mul_right_cancel₀ (pow_ne_zero 2 hz) (by rw [ω₀]; ring),
    mul_right_cancel₀ (pow_ne_zero 3 hz) (by rw [ω₁]; ring)⟩

/-- The coordinates times the square and the cube of a factor, and the same for the opposite point. -/
theorem jacN_scale {a b X N Z X' N' u v c : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ω₀ : X' = X * u)
    (ω₁ : N' = N * v) (ω₂ : v = u * c) (ω₃ : u = c ^ 2) (ν : c ≠ 0) :
    Rep.jacN (P : Pt a b) X' N' (c * Z) ∧ Rep.jacN (-P : Pt a b) X' N' (-(c * Z)) := by
  obtain ⟨_, _, h, hz, rfl, rfl⟩ := π
  subst ω₀ ω₁ ω₂ ω₃
  exact ⟨⟨_, _, h, mul_ne_zero ν hz, by ring, by ring⟩,
    ⟨_, _, h.neg, neg_ne_zero.2 (mul_ne_zero ν hz), by ring, by ring⟩⟩

theorem jacN_opp {a b X N Z : F} {P : Pt a b} (π : Rep.jacN P X N Z) : Rep.jacN (-P : Pt a b) X (-N) Z := by
  obtain ⟨_, _, h, hz, rfl, e⟩ := π; exact ⟨_, _, h.neg, hz, rfl, by linear_combination -e⟩

theorem jacW3_jacN {a b X N Z w : F} {P : Pt a b} (π : Rep.jacW3 P X N Z w) : Rep.jacN (P : Pt a b) X N Z := by
  obtain ⟨_, _, h, hz, e, e', -⟩ := π; exact ⟨_, _, h, hz, e, e'⟩

theorem jacN_jacW3 {a b X N Z w : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ω : 3 * w = a * Z ^ 4) :
    Rep.jacW3 (P : Pt a b) X N Z w := by
  obtain ⟨_, _, h, hz, e, e'⟩ := π; exact ⟨_, _, h, hz, e, e', ω⟩

variable [DecidableEq F]

theorem jac_diff {a b X₁ Y₁ Z X₂ Y₂ : F} {P Q : Pt a b} (π₁ : Rep.jac P X₁ Y₁ Z) (π₂ : Rep.jac Q X₂ Y₂ Z)
    (ξ_0 : P ≠ Q) (ξ_1 : P ≠ -Q) : X₁ - X₂ ≠ 0 :=
  (Over.sub_ne_zero_iff π₁.over.2 π₁.over.1 π₂.over.1).2 ⟨sub_ne_zero.2 ξ_0, fun h => ξ_1 (eq_neg_of_add_eq_zero_left h)⟩

theorem jacN_diff {a b X₁ N₁ Z X₂ N₂ : F} {P Q : Pt a b} (π₁ : Rep.jacN P X₁ N₁ Z) (π₂ : Rep.jacN Q X₂ N₂ Z)
    (ξ_0 : P ≠ Q) (ξ_1 : P ≠ -Q) : X₁ - X₂ ≠ 0 :=
  (Over.sub_ne_zero_iff π₁.over.2 π₁.over.1 π₂.over.1).2 ⟨sub_ne_zero.2 ξ_0, fun h => ξ_1 (eq_neg_of_add_eq_zero_left h)⟩

theorem jacN_ord {a b X N Z : F} {P : Pt a b} (π : Rep.jacN P X N Z) (ξ_0 : (2 : ℤ) • P ≠ 0) : N ≠ 0 :=
  (Over.n_ne_zero_iff π.over.2 π.over.1).2 (by rwa [two_zsmul] at ξ_0)

/-- The chord over a denominator that grows by `t = (X₁ - X₂) g`; `s` is the slope times the new denominator. -/
theorem jacN_chord (h₂ : (2 : F) ≠ 0) {a b X₁ N₁ Z X₂ N₂ g t s X N Z' : F} {P Q : Pt a b}
    (π₁ : Rep.jacN P X₁ N₁ Z) (π₂ : Rep.jacN Q X₂ N₂ Z) (ν : t ≠ 0) (ω₀ : t = (X₁ - X₂) * g)
    (ω₁ : 2 * s = (N₁ - N₂) * g) (ω₂ : X = s ^ 2 - (X₁ + X₂) * t ^ 2)
    (ω₃ : N = 2 * s * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) (ω₄ : Z' = Z * t) : Rep.jacN (P + Q : Pt a b) X N Z' :=
  have hz : Z' ≠ 0 := ω₄ ▸ mul_ne_zero π₁.over.2 ν
  (Over.chord h₂ π₁.over.1 π₂.over.1 g t (2 * s) hz ω₄ ω₀ ω₁ (by rw [ω₂]; ring) ω₃).1.jacN hz

/-- The tangent over a denominator that grows by `t = N₁ g`. -/
theorem jacL_tangent (h₂ : (2 : F) ≠ 0) {a b X₁ N₁ Z L g t s X N Z' : F} {P : Pt a b}
    (π₁ : Rep.jacL P X₁ N₁ Z L) (ν : t ≠ 0) (ω₀ : t = N₁ * g) (ω₁ : s = L * g)
    (ω₂ : X = s ^ 2 - 2 * X₁ * t ^ 2) (ω₃ : N = 2 * s * (X₁ * t ^ 2 - X) - N₁ * t ^ 3) (ω₄ : Z' = Z * t) :
    Rep.jacN ((2 : ℤ) • P : Pt a b) X N Z' := by
  have hz : Z' ≠ 0 := ω₄ ▸ mul_ne_zero π₁.over.2.1 ν
  rw [two_zsmul]
  exact (Over.tangent h₂ π₁.over.1 π₁.over.2.2 g t (2 * s) hz ω₄ ω₀ (by rw [ω₁]; ring) (by rw [ω₂]; ring) ω₃).1.jacN hz

end NistP.Link.Lemmas
