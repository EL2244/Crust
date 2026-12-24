import NistP.Formulas.Repr
import Mathlib.Tactic.FieldSimp

/-!
# When a formula is right by accident

A chord formula that is given two equal points, or an inverse of 0, works with a slope that is not tied to the points.
These lemmas say for which slopes and points the result is right all the same. They serve the theorems
`exactly` in `Formulas/Exact`.
-/
namespace NistP.Accident

variable {F : Type*} [Field F] [DecidableEq F] {a b : F} {P Q : Pt a b}

/-- With slope 0, the sum is right exactly if the line through the points is horizontal. -/
theorem flat {x₁ y₁ x₂ y₂ l X Y : F} (π₁ : Rep.aff P x₁ y₁) (π₂ : Rep.aff Q x₂ y₂) (hl : l = 0)
    (eX : X = l ^ 2 - x₁ - x₂) (eY : Y = l * (x₁ - X) - y₁) :
    Rep.aff (P + Q) X Y ↔ y₂ = y₁ ∧ x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + a = 0 := by
  obtain ⟨_, _, h₁, rfl, rfl⟩ := π₁
  obtain ⟨_, _, h₂, rfl, rfl⟩ := π₂
  subst hl
  constructor
  · rintro ⟨_, _, h, rfl, rfl⟩
    obtain ⟨l, _, _, r₁, r₂, e, -, h'⟩ := h₁.exists_line h₂ h.ne_zero
    have : l = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination eX - (h.unique h').1 - e)
    subst this
    exact ⟨by linear_combination r₁, by linear_combination -r₂⟩
  · rintro ⟨r₁, r₂⟩
    exact ⟨_, _, h₁.of_line h₂ (l := 0) (by linear_combination r₁) (by linear_combination -r₂), eX, by rw [eY, eX]⟩

/-- Minus twice a point is `(0, 0)` exactly if `b = 0` and `x^2 = a`. -/
theorem origin {X Y W x y : F} (π₁ : Rep.jac P X Y W) (e : P = Q) (hx : x = 0) (hy : y = 0) :
    Rep.aff (-P - Q) x y ↔ b = 0 ∧ X ^ 2 = a * W ^ 4 := by
  obtain ⟨u, v, h, hW, rfl, rfl⟩ := π₁
  subst e hx hy
  have hv := h.eqn
  constructor
  · rintro ⟨_, _, h', rfl, rfl⟩
    have h'' : IsAff (P + P) 0 (-0) := h'.neg.congr (by abel1)
    obtain ⟨l, _, _, -, r, e₁, e₂, k⟩ := h.exists_line h h''.ne_zero
    obtain ⟨rfl, rfl⟩ := h''.unique k
    exact ⟨by linear_combination -h'.eqn, by linear_combination W ^ 4 * (r + 2 * u * e₁ - 2 * l * e₂)⟩
  · rintro ⟨rfl, r⟩
    have ra : u ^ 2 = a := mul_right_cancel₀ (pow_ne_zero 4 hW) (by linear_combination r)
    have hu : u ≠ 0 := by
      rintro rfl
      have : v = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination hv)
      exact h.tangent_ne (by rw [this, mul_zero]) (by linear_combination -ra)
    obtain ⟨i, hi⟩ := exists_inv hu
    have k := (h.of_line h (l := v * i) (by ring) (by
      linear_combination 2 * i * hv - (2 * i * u - 1) * ra + 4 * u ^ 2 * hi)).neg
    have e₁ : (v * i) ^ 2 - u - u = 0 := by
      linear_combination i ^ 2 * hv - i ^ 2 * u * ra + 2 * u * (i * u + 1) * hi
    exact ⟨_, _, k.congr (by abel1), e₁.symm, by rw [e₁]; linear_combination v * hi⟩

/-- The chord formula at two equal points, with any number `l` as the slope: right exactly if `l` is the slope of
the tangent, or minus it at a point of order three. -/
theorem tangent {x y l : F} (h : IsAff P x y) :
    IsAff (P + P) (l ^ 2 - 2 * x) (l * (x - (l ^ 2 - 2 * x)) - y) ↔ 2 * y ≠ 0 ∧
      (2 * y * l) ^ 2 = (3 * x ^ 2 + a) ^ 2 ∧ (2 * y * l - (3 * x ^ 2 + a)) * (l ^ 2 - 3 * x) = 0 := by
  constructor
  · intro h'
    obtain ⟨m, _, _, -, r, rfl, rfl, k⟩ := h.exists_line h h'.ne_zero
    obtain ⟨e₁, e₂⟩ := h'.unique k
    refine ⟨h.two_mul_y_ne h'.ne_zero, ?_, ?_⟩
    · linear_combination 4 * y ^ 2 * e₁ + (2 * y * m + 3 * x ^ 2 + a) * r
    · linear_combination (l ^ 2 - 3 * x) * r - 2 * y * e₂ - 2 * y * m * e₁
  · rintro ⟨hy, e₁, e₂⟩
    obtain ⟨i, hi⟩ := exists_inv hy
    have r : (3 * x ^ 2 + a) * i * (2 * y) = 3 * x ^ 2 + a := by linear_combination (3 * x ^ 2 + a) * hi
    have k := h.double hy r
    generalize (3 * x ^ 2 + a) * i = m at r k
    have f₁ : m ^ 2 = l ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hy) (by
      linear_combination (2 * y * m + 3 * x ^ 2 + a) * r - e₁)
    have f₂ : m * (x - (l ^ 2 - 2 * x)) = l * (x - (l ^ 2 - 2 * x)) :=
      mul_left_cancel₀ hy (by linear_combination e₂ - (l ^ 2 - 3 * x) * r)
    rwa [f₁, f₂] at k

/-- The same over a common denominator, with `u` for `2 Z t` times the slope. -/
theorem slope (h₂ : (2 : F) ≠ 0) {X N Z t u X' N' Z' : F} (π : Rep.jacN P X N Z) (e : Q = P + P)
    (ht : t ≠ 0) (eX : X' = u ^ 2 - 8 * X * t ^ 2) (eN : N' = 2 * u * (4 * X * t ^ 2 - X') - 8 * N * t ^ 3)
    (eZ : Z' = 2 * Z * t) :
    Rep.jacN Q X' N' Z' ↔ N ≠ 0 ∧ (u * N) ^ 2 = (2 * t * (3 * X ^ 2 + a * Z ^ 4)) ^ 2 ∧
      (u * N - 2 * t * (3 * X ^ 2 + a * Z ^ 4)) * (u ^ 2 - 12 * X * t ^ 2) = 0 := by
  obtain ⟨x, y, h, hZ, rfl, rfl⟩ := π
  have hZ' : Z' ≠ 0 := eZ ▸ mul_ne_zero (mul_ne_zero h₂ hZ) ht
  obtain ⟨l, rfl⟩ : ∃ l, u = l * Z' := ⟨u / Z', (div_mul_cancel₀ _ hZ').symm⟩
  have fX : X' = (l ^ 2 - 2 * x) * Z' ^ 2 := by rw [eX, eZ]; ring
  have fN : N' = 2 * (l * (x - (l ^ 2 - 2 * x)) - y) * Z' ^ 3 := by rw [eN, fX, eZ]; ring
  have c := mul_ne_zero hZ' (pow_ne_zero 3 hZ)
  have : Rep.jacN Q X' N' Z' ↔ IsAff (P + P) (l ^ 2 - 2 * x) (l * (x - (l ^ 2 - 2 * x)) - y) := by
    subst e
    refine ⟨fun ⟨x', y', k, _, gX, gN⟩ => ?_, fun k => ⟨_, _, k, hZ', fX, fN⟩⟩
    rwa [mul_left_cancel₀ h₂ (mul_right_cancel₀ (pow_ne_zero 3 hZ') (fN.symm.trans gN)),
      mul_right_cancel₀ (pow_ne_zero 2 hZ') (fX.symm.trans gX)]
  rw [this, tangent h]
  refine and_congr (by simp [hZ]) (and_congr ⟨fun k => ?_, fun k => ?_⟩ ⟨fun k => ?_, fun k => ?_⟩)
  · rw [eZ]; linear_combination (2 * Z * t * Z ^ 3) ^ 2 * k
  · exact mul_left_cancel₀ (pow_ne_zero 2 c) (by rw [eZ] at k ⊢; linear_combination k)
  · rw [eZ]; linear_combination (2 * Z * t * Z ^ 3) * (2 * Z * t) ^ 2 * k
  · exact mul_left_cancel₀ (mul_ne_zero c (pow_ne_zero 2 hZ')) (by rw [eZ] at k ⊢; linear_combination k)

/-- The same in plain Jacobian coordinates, with `u` for `Z t` times the slope. -/
theorem slope' (h₂ : (2 : F) ≠ 0) {X Y Z t u X' Y' : F} (π : Rep.jac P X Y Z) (e : Q = P + P)
    (ht : t ≠ 0) (eX : X' = u ^ 2 - 2 * X * t ^ 2) (eY : Y' = u * (X * t ^ 2 - X') - Y * t ^ 3) :
    Rep.jac Q X' Y' (Z * t) ↔ Y ≠ 0 ∧ (2 * u * Y) ^ 2 = (t * (3 * X ^ 2 + a * Z ^ 4)) ^ 2 ∧
      (2 * u * Y - t * (3 * X ^ 2 + a * Z ^ 4)) * (u ^ 2 - 3 * X * t ^ 2) = 0 := by
  obtain ⟨x, y, h, hZ, rfl, rfl⟩ := π
  have hZ' := mul_ne_zero hZ ht
  obtain ⟨l, rfl⟩ : ∃ l, u = l * (Z * t) := ⟨u / (Z * t), (div_mul_cancel₀ _ hZ').symm⟩
  have fX : X' = (l ^ 2 - 2 * x) * (Z * t) ^ 2 := by rw [eX]; ring
  have fY : Y' = (l * (x - (l ^ 2 - 2 * x)) - y) * (Z * t) ^ 3 := by rw [eY, fX]; ring
  have c := mul_ne_zero hZ' (pow_ne_zero 3 hZ)
  have : Rep.jac Q X' Y' (Z * t) ↔ IsAff (P + P) (l ^ 2 - 2 * x) (l * (x - (l ^ 2 - 2 * x)) - y) := by
    subst e
    refine ⟨fun ⟨x', y', k, _, gX, gY⟩ => ?_, fun k => ⟨_, _, k, hZ', fX, fY⟩⟩
    rwa [mul_right_cancel₀ (pow_ne_zero 3 hZ') (fY.symm.trans gY),
      mul_right_cancel₀ (pow_ne_zero 2 hZ') (fX.symm.trans gX)]
  rw [this, tangent h]
  refine and_congr (by simp [hZ, h₂]) (and_congr ⟨fun k => ?_, fun k => ?_⟩ ⟨fun k => ?_, fun k => ?_⟩)
  · linear_combination (Z * t * Z ^ 3) ^ 2 * k
  · exact mul_left_cancel₀ (pow_ne_zero 2 c) (by linear_combination k)
  · linear_combination (Z * t * Z ^ 3) * (Z * t) ^ 2 * k
  · exact mul_left_cancel₀ (mul_ne_zero c (pow_ne_zero 2 hZ')) (by linear_combination k)

/-- The odd multiples of the point `(0, 0)` are that point. -/
theorem odd_of_origin {x y X N : F} (π : Rep.aff P x y) (hx : x = 0) (hy : y = 0) (k : ℤ) {m : ℤ}
    (hm : m = 2 * k + 1) (eX : X = 0) (eN : N = 0) : Rep.affN (m • P) X N := by
  obtain ⟨_, _, h, rfl, rfl⟩ := π
  have := h.add_self_eq_zero hy
  refine ⟨_, _, h.congr ?_, eX.trans hx.symm, by rw [eN, hy, mul_zero]⟩
  rw [hm, add_smul, mul_comm, mul_smul, two_smul, this, smul_zero, zero_add, one_smul, sub_self]

/-- If `3 P` and `5 P` are `(0, 0)`, then so is `P`. -/
theorem origin_of_odd (h₂ : (2 : F) ≠ 0) {x y X N X' N' : F} (π : Rep.aff P x y)
    (π₃ : Rep.affN ((3 : ℤ) • P) X N) (π₅ : Rep.affN ((5 : ℤ) • P) X' N') (eX : X = 0) (eN : N = 0)
    (eX' : X' = 0) (eN' : N' = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨_, _, h, rfl, rfl⟩ := π
  obtain ⟨_, _, h₃, rfl, rfl⟩ := π₃
  obtain ⟨_, _, h₅, rfl, rfl⟩ := π₅
  rw [eX, (mul_eq_zero.1 eN).resolve_left h₂] at h₃
  rw [eX', (mul_eq_zero.1 eN').resolve_left h₂] at h₅
  have := h₅.point_eq h₃
  exact h.same h₃ (by linear_combination (norm := abel1) (-1 : ℤ) • this)

omit [DecidableEq F] in
theorem same {x₁ y₁ x₂ y₂ : F} (π₁ : Rep.aff P x₁ y₁) (π₂ : Rep.aff Q x₂ y₂) (e : P = Q) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  obtain ⟨_, _, h₁, rfl, rfl⟩ := π₁
  obtain ⟨_, _, h₂, rfl, rfl⟩ := π₂
  exact h₁.unique (e ▸ h₂)

omit [DecidableEq F] in
theorem same_jac {X₁ Y₁ X₂ Y₂ Z : F} (π₁ : Rep.jac P X₁ Y₁ Z) (π₂ : Rep.jac Q X₂ Y₂ Z) (e : P = Q) :
    X₁ = X₂ ∧ Y₁ = Y₂ := by
  obtain ⟨_, _, h₁, -, rfl, rfl⟩ := π₁
  obtain ⟨_, _, h₂, -, rfl, rfl⟩ := π₂
  obtain ⟨rfl, rfl⟩ := h₁.unique (e ▸ h₂)
  exact ⟨rfl, rfl⟩

omit [DecidableEq F] in
theorem same_jacN {X₁ N₁ X₂ N₂ Z : F} (π₁ : Rep.jacN P X₁ N₁ Z) (π₂ : Rep.jacN Q X₂ N₂ Z) (e : P = Q) :
    X₁ = X₂ ∧ N₁ = N₂ := by
  obtain ⟨_, _, h₁, -, rfl, rfl⟩ := π₁
  obtain ⟨_, _, h₂, -, rfl, rfl⟩ := π₂
  obtain ⟨rfl, rfl⟩ := h₁.unique (e ▸ h₂)
  exact ⟨rfl, rfl⟩

omit [DecidableEq F] in
theorem opposite_jacN {X₁ N₁ X₂ N₂ Z : F} (π₁ : Rep.jacN P X₁ N₁ Z) (π₂ : Rep.jacN Q X₂ N₂ Z)
    (e : P = -Q) : X₁ = X₂ ∧ -N₁ = N₂ := by
  obtain ⟨_, _, h₁, -, rfl, rfl⟩ := π₁
  obtain ⟨_, _, h₂, -, rfl, rfl⟩ := π₂
  obtain ⟨rfl, rfl⟩ := h₁.unique (e ▸ h₂.neg)
  exact ⟨rfl, by ring⟩

end NistP.Accident
