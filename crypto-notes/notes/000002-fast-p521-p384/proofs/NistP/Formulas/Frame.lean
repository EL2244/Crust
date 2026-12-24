import NistP.Formulas.Line
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Scaling a curve (frames)

For `c ≠ 0` the map `(x, y) ↦ (c^2 x, c^3 y)` is an isomorphism of groups from
`y^2 = x^3 + a x + b` to `y^2 = x^3 + a c^4 x + b c^6`. Points in Jacobian coordinates that share
the denominator `c` are affine points of the second curve, so a formula for affine points on a
curve with any `a` applies to them.

This is the standard change of variables; see J. H. Silverman, *The Arithmetic of Elliptic Curves*, III.1.
-/
namespace NistP

open WeierstrassCurve

variable {F : Type*} [Field F] {a b a' b' : F}

/-- A solution of the curve's equation with `2 y ≠ 0` is a point. -/
theorem exists_point {x y : F} (h : y ^ 2 = x ^ 3 + a * x + b) (hy : 2 * y ≠ 0) :
    ∃ P : Pt a b, IsAff P x y :=
  ⟨.some x y ((short_nonsingular_iff x y).2 ⟨h, .inr hy⟩), _, rfl⟩

theorem scale_nonsingular {c : F} (hc : c ≠ 0) (ha : a' = a * c ^ 4) (hb : b' = b * c ^ 6) {x y : F}
    (h : (short a b).Nonsingular x y) : (short a' b').Nonsingular (c ^ 2 * x) (c ^ 3 * y) := by
  rw [short_nonsingular_iff] at h ⊢
  subst ha hb
  refine ⟨by linear_combination c ^ 6 * h.1, h.2.imp (fun h e => h ?_) (fun h e => h ?_)⟩
  · apply mul_left_cancel₀ (pow_ne_zero 4 hc); linear_combination e
  · apply mul_left_cancel₀ (pow_ne_zero 3 hc); linear_combination e

/-- The map `(x, y) ↦ (c^2 x, c^3 y)`. -/
def scalePt {c : F} (hc : c ≠ 0) (ha : a' = a * c ^ 4) (hb : b' = b * c ^ 6) : Pt a b → Pt a' b'
  | .zero => .zero
  | .some x y h => .some (c ^ 2 * x) (c ^ 3 * y) (scale_nonsingular hc ha hb h)

section
variable {c : F} (hc : c ≠ 0) (ha : a' = a * c ^ 4) (hb : b' = b * c ^ 6)

theorem scalePt_zero : scalePt hc ha hb 0 = 0 := rfl

theorem scalePt_isAff {P : Pt a b} {x y : F} (h : IsAff P x y) :
    IsAff (scalePt hc ha hb P) (c ^ 2 * x) (c ^ 3 * y) := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨_, rfl⟩

include hc ha in
theorem scale_inv_a : a = a' * c⁻¹ ^ 4 := by rw [ha]; field_simp

include hc hb in
theorem scale_inv_b : b = b' * c⁻¹ ^ 6 := by rw [hb]; field_simp

variable [DecidableEq F]

theorem scalePt_add (P Q : Pt a b) :
    scalePt hc ha hb (P + Q) = scalePt hc ha hb P + scalePt hc ha hb Q := by
  by_cases hP : P = 0
  · rw [hP, zero_add, scalePt_zero, zero_add]
  by_cases hQ : Q = 0
  · rw [hQ, add_zero, scalePt_zero, add_zero]
  obtain ⟨x₁, y₁, h₁⟩ := exists_isAff hP
  obtain ⟨x₂, y₂, h₂⟩ := exists_isAff hQ
  have s₁ := scalePt_isAff hc ha hb h₁
  have s₂ := scalePt_isAff hc ha hb h₂
  by_cases hx : x₁ = x₂
  · rcases (h₁.x_eq_iff h₂).1 hx with e | e
    · subst e
      by_cases hy : 2 * y₁ = 0
      · rw [h₁.add_self_eq_zero_iff.2 hy, scalePt_zero,
          s₁.add_self_eq_zero_iff.2 (by linear_combination c ^ 3 * hy)]
      · have hl : (3 * x₁ ^ 2 + a) / (2 * y₁) * (2 * y₁) = 3 * x₁ ^ 2 + a := div_mul_cancel₀ _ hy
        generalize (3 * x₁ ^ 2 + a) / (2 * y₁) = l at hl
        have hy' : 2 * (c ^ 3 * y₁) ≠ 0 := by
          intro h; apply hy; apply mul_left_cancel₀ (pow_ne_zero 3 hc); linear_combination h
        have d := s₁.double (l := c * l) hy' (by rw [ha]; linear_combination c ^ 4 * hl)
        refine (scalePt_isAff hc ha hb (h₁.double hy hl)).point_eq ?_
        convert d using 1 <;> ring
    · subst e
      have n := s₂.neg
      have e : y₁ = -y₂ := (h₁.unique h₂.neg).2
      rw [neg_add_cancel, scalePt_zero, eq_comm, add_eq_zero_iff_eq_neg]
      refine s₁.point_eq ?_
      convert n using 1
      · rw [hx]
      · rw [e]; ring
  · have hl : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ (sub_ne_zero.2 hx)
    generalize (y₁ - y₂) / (x₁ - x₂) = l at hl
    have hx' : c ^ 2 * x₁ ≠ c ^ 2 * x₂ := fun h => hx (mul_left_cancel₀ (pow_ne_zero 2 hc) h)
    have d := s₁.add s₂ (l := c * l) hx' (by linear_combination c ^ 3 * hl)
    refine (scalePt_isAff hc ha hb (h₁.add h₂ hx hl)).point_eq ?_
    convert d using 1 <;> ring

omit [DecidableEq F] in
theorem scalePt_inv (P : Pt a b) :
    scalePt (inv_ne_zero hc) (scale_inv_a hc ha) (scale_inv_b hc hb) (scalePt hc ha hb P) = P := by
  by_cases hP : P = 0
  · rw [hP]; rfl
  obtain ⟨x, y, h⟩ := exists_isAff hP
  refine (scalePt_isAff _ _ _ (scalePt_isAff hc ha hb h)).point_eq ?_
  convert h using 1 <;> field_simp

/-- STATUS: For `c ≠ 0` the map `(x, y) ↦ (c^2 x, c^3 y)` is an isomorphism of the group of
`y^2 = x^3 + a x + b` with that of `y^2 = x^3 + a c^4 x + b c^6`. -/
def scaleEquiv : Pt a b ≃+ Pt a' b' where
  toFun := scalePt hc ha hb
  invFun := scalePt (inv_ne_zero hc) (scale_inv_a hc ha) (scale_inv_b hc hb)
  left_inv := scalePt_inv hc ha hb
  right_inv Q := by
    by_cases hQ : Q = 0
    · rw [hQ]; rfl
    obtain ⟨x, y, h⟩ := exists_isAff hQ
    refine (scalePt_isAff hc ha hb (scalePt_isAff _ _ _ h)).point_eq ?_
    convert h using 1 <;> field_simp
  map_add' := scalePt_add hc ha hb

theorem scaleEquiv_isAff {P : Pt a b} {x y : F} (h : IsAff P x y) :
    IsAff (scaleEquiv hc ha hb P) (c ^ 2 * x) (c ^ 3 * y) := scalePt_isAff hc ha hb h

theorem isAff_of_scaleEquiv {P : Pt a b} {x y : F} (h : IsAff (scaleEquiv hc ha hb P) x y) :
    IsAff P (x / c ^ 2) (y / c ^ 3) := by
  have := scalePt_isAff (inv_ne_zero hc) (scale_inv_a hc ha) (scale_inv_b hc hb) h
  rw [show scaleEquiv hc ha hb P = scalePt hc ha hb P from rfl, scalePt_inv hc ha hb] at this
  convert this using 1 <;> field_simp

end

section
variable [DecidableEq F]

/-- The isomorphism onto the curve on which points with the common denominator `c` are affine. -/
abbrev frame {c : F} (hc : c ≠ 0) : Pt a b ≃+ Pt (a * c ^ 4) (b * c ^ 6) := scaleEquiv hc rfl rfl

theorem scaleEquiv_isAff_iff {c : F} (hc : c ≠ 0) (ha : a' = a * c ^ 4) (hb : b' = b * c ^ 6)
    {P : Pt a b} {x y : F} :
    IsAff (scaleEquiv hc ha hb P) (c ^ 2 * x) (c ^ 3 * y) ↔ IsAff P x y := by
  refine ⟨fun h => ?_, scaleEquiv_isAff hc ha hb⟩
  have := isAff_of_scaleEquiv hc ha hb h
  convert this using 1 <;> field_simp

theorem frame_isAff_iff {c : F} (hc : c ≠ 0) {P : Pt a b} {x y : F} :
    IsAff (frame hc P) (c ^ 2 * x) (c ^ 3 * y) ↔ IsAff P x y := scaleEquiv_isAff_iff hc rfl rfl

end

end NistP
