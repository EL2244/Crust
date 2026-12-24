import NistP.Spec.ExecThm

/-!
# Small torsion and the quadratic twist

Since `p ≡ 3 (mod 4)`, the curve `y^2 = x^3 - 3x - b` is the quadratic twist. Every `x` in `F_p` is the
x-coordinate of a point of the curve, or else `-x` is the x-coordinate of a point of the twist. So the
orders of the two groups decide whether the 2- and 3-division polynomials have roots.
-/
namespace NistP

section
variable {F : Type*} [Field F] [DecidableEq F] {a b : F}

/-- A point with `2 y ≠ 0` has order three exactly if its x-coordinate is a root of the
3-division polynomial. -/
theorem IsAff.three_smul_eq_zero_iff {P : Pt a b} {x y : F} (h : IsAff P x y) (hy : 2 * y ≠ 0) :
    3 • P = 0 ↔ 3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2 = 0 := by
  have hl : (3 * x ^ 2 + a) / (2 * y) * (2 * y) = 3 * x ^ 2 + a := div_mul_cancel₀ _ hy
  generalize (3 * x ^ 2 + a) / (2 * y) = l at hl
  have h2 := h.double hy hl
  have key : (l ^ 2 - 2 * x - x) * (2 * y) ^ 2
      = -(3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2) := by
    linear_combination (l * (2 * y) + (3 * x ^ 2 + a)) * hl - 12 * x * h.eqn
  have hP : P + P ≠ P := fun e => h.ne_zero (by simpa using e)
  rw [← neg_eq_zero (a := _ - a ^ 2), ← key, mul_eq_zero, or_iff_left (pow_ne_zero _ hy),
    sub_eq_zero, h2.x_eq_iff h, or_iff_right hP, three_nsmul, add_eq_zero_iff_eq_neg', ]
end

namespace Curve
variable (C : Curve)

/-- The points of the quadratic twist `y^2 = x^3 - 3x - b`. -/
abbrev Twist := Pt (-3 : C.F) (-(C.b : C.F))

/-- The order of the quadratic twist. -/
def twistOrder : ℕ := 2 * C.p + 2 - C.n

/-- STATUS: The quadratic twist has `2 p + 2 - n` points. -/
theorem card_twist : Nat.card C.Twist = C.twistOrder := by
  have := card_add_card_neg C.p_mod_four C.disc_ne
  rw [C.card_eq] at this
  exact Nat.eq_sub_of_add_eq' this

theorem twistOrder_smul (T : C.Twist) : C.twistOrder • T = 0 :=
  C.card_twist ▸ card_nsmul_eq_zero'

variable {C}

theorem prime_smul_ne_zero {q : ℕ} (hq : q.Prime) (hn : q ≠ C.n) {P : C.Point} (h : P ≠ 0) :
    q • P ≠ 0 := fun e =>
  hn ((Nat.prime_dvd_prime_iff_eq hq C.n_prime).1 (C.card_eq ▸ prime_dvd_card hq h e))

/-- No point has order two. -/
theorem two_mul_y_ne_zero {P : C.Point} {x y : C.F} (h : IsAff P x y) : 2 * y ≠ 0 := fun e =>
  prime_smul_ne_zero Nat.prime_two (by have := C.three_lt_n; omega) h.ne_zero
    (by rw [two_nsmul]; exact h.add_self_eq_zero_iff.2 e)

/-- STATUS: The cubic `x^3 - 3x + b` has no root in `F_p`. -/
theorem cubic_ne_zero (x : C.F) : x ^ 3 + (-3) * x + C.b ≠ 0 := fun e => by
  obtain ⟨P, h⟩ := exists_isAff_of_eqn (C := C) (x := x) (y := 0) (by rw [e]; ring)
  exact two_mul_y_ne_zero h (mul_zero _)

/-- The x-coordinate of a point is not a root of the 3-division polynomial. -/
theorem psi3_ne_zero_of_isAff {P : C.Point} {x y : C.F} (h : IsAff P x y) :
    3 * x ^ 4 - 18 * x ^ 2 + 12 * C.b * x - 9 ≠ 0 := fun e =>
  prime_smul_ne_zero Nat.prime_three C.three_lt_n.ne h.ne_zero
    ((h.three_smul_eq_zero_iff (two_mul_y_ne_zero h)).2 (by linear_combination e))

theorem exists_twist_of_eqn {x y : C.F} (h : y ^ 2 = x ^ 3 + (-3) * x + -C.b) :
    ∃ T : C.Twist, IsAff T x y :=
  exists_isAff_of_disc C.two_ne_zero' (by rw [neg_sq]; exact C.disc_ne) h

/-- STATUS: Every `x` in `F_p` is the x-coordinate of a point of the curve, or `-x` is the x-coordinate of a
point of the twist, and not both. -/
theorem curve_xor_twist (x : C.F) :
    Xor (∃ (P : C.Point) (y : C.F), IsAff P x y) (∃ (T : C.Twist) (y : C.F), IsAff T (-x) y) := by
  have hs : ¬IsSquare (-1 : C.F) := fun h => ZMod.exists_sq_eq_neg_one_iff.1 h C.p_mod_four
  have hf := cubic_ne_zero x
  have both : ¬((∃ (P : C.Point) (y : C.F), IsAff P x y) ∧
      ∃ (T : C.Twist) (y : C.F), IsAff T (-x) y) := by
    rintro ⟨⟨P, y, h⟩, T, z, h'⟩
    have hy : y ≠ 0 := right_ne_zero_of_mul (two_mul_y_ne_zero h)
    exact hs ⟨z / y, by field_simp; linear_combination -h.eqn - h'.eqn⟩
  by_cases hq : IsSquare (x ^ 3 + (-3) * x + C.b)
  · obtain ⟨y, hy⟩ := hq
    obtain ⟨P, h⟩ := exists_isAff_of_eqn (C := C) (x := x) (y := y) (by rw [hy]; ring)
    exact .inl ⟨⟨P, y, h⟩, fun h' => both ⟨⟨P, y, h⟩, h'⟩⟩
  · have : IsSquare (-1 * (x ^ 3 + (-3) * x + C.b)) := by
      rw [← quadraticChar_one_iff_isSquare (mul_ne_zero (by simp) hf), map_mul,
        quadraticChar_neg_one_iff_not_isSquare.2 hs, quadraticChar_neg_one_iff_not_isSquare.2 hq]
      rfl
    obtain ⟨y, hy⟩ := this
    obtain ⟨T, h⟩ := exists_twist_of_eqn (C := C) (x := -x) (y := y) (by linear_combination -hy)
    exact .inr ⟨⟨T, y, h⟩, fun h' => both ⟨h', T, y, h⟩⟩

/-- No point of the twist has order two. -/
theorem twist_two_mul_y_ne_zero {T : C.Twist} {x y : C.F} (h : IsAff T x y) : 2 * y ≠ 0 := fun e =>
  cubic_ne_zero (-x) (by
    have hy : y = 0 := (mul_eq_zero.1 e).resolve_left C.two_ne_zero'
    have := h.eqn
    rw [hy] at this
    linear_combination this)

/-- If three does not divide the order of the twist, the 3-division polynomial has no root. -/
theorem psi3_ne_zero (h3 : ¬3 ∣ C.twistOrder) (x : C.F) :
    3 * x ^ 4 - 18 * x ^ 2 + 12 * C.b * x - 9 ≠ 0 := by
  rcases curve_xor_twist x with ⟨⟨P, y, h⟩, -⟩ | ⟨⟨T, y, h⟩, -⟩
  · exact psi3_ne_zero_of_isAff h
  · refine fun e => h3 (C.card_twist ▸ prime_dvd_card Nat.prime_three h.ne_zero ?_)
    exact (h.three_smul_eq_zero_iff (twist_two_mul_y_ne_zero h)).2 (by linear_combination e)

end Curve
end NistP
