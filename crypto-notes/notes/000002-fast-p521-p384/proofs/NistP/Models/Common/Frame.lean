import NistP.Formulas.OverRep
import Mathlib.GroupTheory.OrderOfElement

/-!
# The curve of a scale

For `f ≠ 0` the map `(x, y) ↦ (x f^2, y f^3)` is an injective homomorphism to the curve
`y^2 = x^3 + a f^4 x + b f^6`. Points that share the denominator `f` are affine points of that curve, so a
formula that holds for any curve can be applied to them as it stands.
Sums of points that share `Z` are due to Meloni (WAIFI 2007); see also Goundar, Joye and Miyaji (ePrint 2010/309).
-/
namespace NistP.Models

open WeierstrassCurve

variable {F : Type*} [Field F] {a b f : F}

theorem nonsingular_frame (hf : f ≠ 0) {x y : F} (h : (short a b).Nonsingular x y) :
    (short (a * f ^ 4) (b * f ^ 6)).Nonsingular (x * f ^ 2) (y * f ^ 3) := by
  rw [short_nonsingular_iff] at h ⊢
  refine ⟨by linear_combination f ^ 6 * h.1, h.2.imp (fun h e => h ?_) (fun h e => h ?_)⟩
  · exact mul_right_cancel₀ (pow_ne_zero 4 hf) (by linear_combination e)
  · exact mul_right_cancel₀ (pow_ne_zero 3 hf) (by linear_combination e)

/-- The point `(x f^2, y f^3)`. -/
def frameMap (hf : f ≠ 0) : Pt a b → Pt (a * f ^ 4) (b * f ^ 6)
  | .zero => .zero
  | .some _ _ h => .some _ _ (nonsingular_frame hf h)

theorem frameMap_isAff (hf : f ≠ 0) {P : Pt a b} {x y : F} (h : IsAff P x y) :
    IsAff (frameMap hf P) (x * f ^ 2) (y * f ^ 3) := by
  obtain ⟨h, rfl⟩ := h
  exact ⟨_, rfl⟩

theorem frameMap_zero (hf : f ≠ 0) : frameMap hf (0 : Pt a b) = 0 := rfl

variable [DecidableEq F]

theorem frameMap_add (hf : f ≠ 0) (P Q : Pt a b) :
    frameMap hf (P + Q) = frameMap hf P + frameMap hf Q := by
  by_cases hP : P = 0
  · rw [hP, frameMap_zero, zero_add, zero_add]
  by_cases hQ : Q = 0
  · rw [hQ, frameMap_zero, add_zero, add_zero]
  obtain ⟨x₁, y₁, h₁⟩ := exists_isAff hP
  obtain ⟨x₂, y₂, h₂⟩ := exists_isAff hQ
  have g₁ := frameMap_isAff hf h₁
  have g₂ := frameMap_isAff hf h₂
  by_cases hx : x₁ = x₂
  · rcases (h₁.x_eq_iff h₂).1 hx with rfl | rfl
    · by_cases hy : 2 * y₁ = 0
      · rw [h₁.add_self_eq_zero_iff.2 hy, frameMap_zero,
          g₁.add_self_eq_zero_iff.2 (by linear_combination f ^ 3 * hy)]
      · obtain ⟨l, hl⟩ : ∃ l, l * (2 * y₁) = 3 * x₁ ^ 2 + a := ⟨_, div_mul_cancel₀ _ hy⟩
        have e := g₁.double (l := l * f) (by
          rw [← mul_assoc]; exact mul_ne_zero hy (pow_ne_zero 3 hf)) (by linear_combination f ^ 4 * hl)
        refine (frameMap_isAff hf (h₁.double hy hl)).point_eq ?_
        convert e using 1 <;> ring
    · have e := (frameMap_isAff hf h₂.neg).point_eq (Q := -frameMap hf Q) (by
        convert g₂.neg using 1; ring)
      rw [neg_add_cancel, e, neg_add_cancel, frameMap_zero]
  · have hx' := sub_ne_zero.2 hx
    obtain ⟨l, hl⟩ : ∃ l, l * (x₁ - x₂) = y₁ - y₂ := ⟨_, div_mul_cancel₀ _ hx'⟩
    have e := g₁.add g₂ (l := l * f) (fun e => hx (mul_right_cancel₀ (pow_ne_zero 2 hf) e))
      (by linear_combination f ^ 3 * hl)
    refine (frameMap_isAff hf (h₁.add h₂ hx hl)).point_eq ?_
    convert e using 1 <;> ring

/-- STATUS: For `f ≠ 0`, the map `(x, y) ↦ (x f^2, y f^3)` is a homomorphism from the points of
`y^2 = x^3 + a x + b` to those of `y^2 = x^3 + a f^4 x + b f^6`. -/
def frameHom (hf : f ≠ 0) : Pt a b →+ Pt (a * f ^ 4) (b * f ^ 6) :=
  AddMonoidHom.mk' (frameMap hf) (frameMap_add hf)

theorem frameHom_isAff (hf : f ≠ 0) {P : Pt a b} {x y : F} (h : IsAff P x y) :
    IsAff (frameHom hf P) (x * f ^ 2) (y * f ^ 3) := frameMap_isAff hf h

theorem frameHom_eq_zero (hf : f ≠ 0) {P : Pt a b} : frameHom hf P = 0 ↔ P = 0 := by
  refine ⟨fun h => by_contra fun hP => ?_, fun h => by rw [h, map_zero]⟩
  obtain ⟨x, y, hP⟩ := exists_isAff hP
  exact (frameHom_isAff hf hP).ne_zero h

/-- STATUS: The map to the curve of a scale is injective. -/
theorem frameHom_injective (hf : f ≠ 0) : Function.Injective (frameHom (a := a) (b := b) hf) :=
  (injective_iff_map_eq_zero _).2 fun _ h => (frameHom_eq_zero hf).1 h

theorem addOrderOf_frameHom (hf : f ≠ 0) (P : Pt a b) : addOrderOf (frameHom hf P) = addOrderOf P :=
  addOrderOf_injective _ (frameHom_injective hf) P

/-- The coordinates of the image determine those of the point. -/
theorem isAff_of_frameHom (hf : f ≠ 0) {P : Pt a b} {X Y : F} (h : IsAff (frameHom hf P) X Y) :
    ∃ x y, IsAff P x y ∧ X = x * f ^ 2 ∧ Y = y * f ^ 3 := by
  obtain ⟨x, y, hP⟩ := exists_isAff fun e : P = 0 => h.ne_zero ((frameHom_eq_zero hf).2 e)
  exact ⟨x, y, hP, h.unique (frameHom_isAff hf hP)⟩

/-- A point at the scale `z` on the curve of `f` is a point at scale `z f`. -/
theorem over_frameHom_iff (hf : f ≠ 0) {P : Pt a b} {z X N : F} :
    Over (frameHom hf P) z X N ↔ Over P (z * f) X N := by
  constructor
  · rintro ⟨x', y', h, rfl, rfl⟩
    obtain ⟨x, y, g, rfl, rfl⟩ := isAff_of_frameHom hf h
    exact ⟨x, y, g, by ring, by ring⟩
  · rintro ⟨x, y, h, rfl, rfl⟩
    exact ⟨_, _, frameHom_isAff hf h, by ring, by ring⟩

theorem jacN_frameHom_iff (hf : f ≠ 0) {P : Pt a b} {X N Z : F} :
    Rep.jacN (frameHom hf P) X N Z ↔ Rep.jacN P X N (Z * f) :=
  ⟨fun h => ((over_frameHom_iff hf).1 h.over.1).jacN (mul_ne_zero h.over.2 hf),
    fun h => ((over_frameHom_iff hf).2 h.over.1).jacN (left_ne_zero_of_mul h.over.2)⟩

theorem jac_frameHom_iff (hf : f ≠ 0) {P : Pt a b} {X Y Z : F} :
    Rep.jac (frameHom hf P) X Y Z ↔ Rep.jac P X Y (Z * f) := by
  constructor
  · rintro ⟨x', y', h, hZ, rfl, rfl⟩
    obtain ⟨x, y, g, rfl, rfl⟩ := isAff_of_frameHom hf h
    exact ⟨x, y, g, mul_ne_zero hZ hf, by ring, by ring⟩
  · rintro ⟨x, y, h, hZ, rfl, rfl⟩
    exact ⟨_, _, frameHom_isAff hf h, left_ne_zero_of_mul hZ, by ring, by ring⟩

theorem jacL_frameHom_iff (hf : f ≠ 0) {P : Pt a b} {X N Z L : F} :
    Rep.jacL (frameHom hf P) X N Z L ↔ Rep.jacL P X N (Z * f) L := by
  constructor
  · rintro ⟨x', y', h, hZ, rfl, rfl, rfl⟩
    obtain ⟨x, y, g, rfl, rfl⟩ := isAff_of_frameHom hf h
    exact ⟨x, y, g, mul_ne_zero hZ hf, by ring, by ring, by ring⟩
  · rintro ⟨x, y, h, hZ, rfl, rfl, rfl⟩
    exact ⟨_, _, frameHom_isAff hf h, left_ne_zero_of_mul hZ, by ring, by ring, by ring⟩

/-- A table entry at the common scale is affine on the scale's curve. -/
theorem affN_frameHom {P : Pt a b} {X N : F} (h : Rep.jacN P X N f) :
    Rep.affN (frameHom h.over.2 P) X N :=
  ((over_frameHom_iff h.over.2).2 (by rw [one_mul]; exact h.over.1)).affN

theorem aff_frameHom {P : Pt a b} {X Y : F} (h : Rep.jac P X Y f) :
    Rep.aff (frameHom h.over.2 P) X Y := by
  obtain ⟨x, y, h', hZ, rfl, rfl⟩ := h
  exact ⟨_, _, frameHom_isAff hZ h', rfl, rfl⟩

end NistP.Models
