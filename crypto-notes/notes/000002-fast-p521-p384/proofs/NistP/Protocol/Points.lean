import NistP.Spec.ExecThm
import Mathlib.Data.Nat.Size
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Small facts on points and square roots

Used by the encodings and by the signature schemes.
-/
namespace NistP.Curve
variable (C : Curve)

theorem two_lt_n : 2 < C.n := by
  have h1 := C.n_lower
  have h2 : 2 ^ 1 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by decide) (by have := C.bits_large; omega)
  omega

theorem two_lt_p : 2 < C.p := C.two_lt_n.trans C.n_lt_p

theorem p_lt_two_n : C.p < 2 * C.n := by
  have h1 := C.n_lower
  have h2 := C.p_upper
  have h3 : C.bits = (C.bits - 1) + 1 := by have := C.bits_large; omega
  rw [h3, pow_succ] at h2
  omega

theorem p_lt_bytes : C.p < 256 ^ C.bytes := by
  have : 2 ^ C.bits ≤ 2 ^ (8 * C.bytes) := Nat.pow_le_pow_right (by decide) C.bits_le
  rw [pow_mul] at this
  exact C.p_upper.trans_le this

theorem n_lt_bytes : C.n < 256 ^ C.bytes := C.n_lt_p.trans C.p_lt_bytes

theorem two_ne_zero_F : (2 : C.F) ≠ 0 := by
  intro h
  have : C.p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 C.p).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by decide) this
  have := C.two_lt_p
  omega

theorem two_ne_zero_S : (2 : C.S) ≠ 0 := by
  intro h
  have : C.n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 C.n).1 (by exact_mod_cast h)
  have := Nat.le_of_dvd (by decide) this
  have := C.two_lt_n
  omega

variable {C}

/-- The right-hand side of the curve equation. -/
def rhs (x : C.F) : C.F := x ^ 3 + (-3) * x + C.b

@[simp] theorem zero_smul_point (P : C.Point) : (0 : C.S) • P = 0 :=
  (smul_eq_zero_iff _ _).2 (.inl rfl)

/-- No point has order two. -/
theorem y_ne_zero {P : C.Point} {x y : C.F} (h : IsAff P x y) : y ≠ 0 := by
  intro hy
  have h2 : P + P = 0 := h.add_self_eq_zero_iff.2 (by rw [hy, mul_zero])
  have h3 : (2 : C.S) • P = 0 := by rw [two_smul, h2]
  rcases smul_eq_zero.1 h3 with h4 | h4
  · exact C.two_ne_zero_S h4
  · exact h.ne_zero h4

/-- `b ≠ 0`, since `(0, 0)` would have order two. -/
theorem b_ne_zero : C.b ≠ 0 := fun hb =>
  let ⟨_, h⟩ := exists_isAff_of_eqn (C := C) (x := 0) (y := 0) (by simp [hb])
  y_ne_zero h rfl

/-- STATUS: `bits` is the bit length of `n` and of `p`. -/
theorem size_eq : C.n.size = C.bits ∧ C.p.size = C.bits := by
  have h := C.bits_large
  have key {m : ℕ} (h1 : 2 ^ (C.bits - 1) < m) (h2 : m < 2 ^ C.bits) : m.size = C.bits := by
    have := Nat.size_le.2 h2
    have := Nat.lt_size.2 h1.le
    omega
  exact ⟨key C.n_lower (C.n_lt_p.trans C.p_upper), key C.p_lower C.p_upper⟩

/-- A non-zero element and its negative have representatives of different parity. -/
theorem val_neg_parity {y : C.F} (h : y ≠ 0) : (-y).val % 2 ≠ y.val % 2 := by
  have h4 := C.p_mod_four
  have hl := ZMod.val_lt y
  rw [ZMod.neg_val, ite_eq_right h]
  omega

/-- STATUS: A finite point is determined by its `x` and the parity of its `y`. -/
theorem eq_of_x_of_parity {P Q : C.Point} {x y y' : C.F} (hP : IsAff P x y) (hQ : IsAff Q x y')
    (h : y.val % 2 = y'.val % 2) : P = Q := by
  rcases (hP.x_eq_iff hQ).1 rfl with e | e
  · exact e
  · have h1 : IsAff P x (-y') := e ▸ hQ.neg
    rw [(hP.unique h1).2] at h
    exact absurd h (val_neg_parity (y_ne_zero hQ))

/-- The candidate for a square root. -/
def sqrtCand (v : C.F) : C.F := v ^ ((C.p + 1) / 4)

theorem sqrtCand_sq (v : C.F) : sqrtCand v ^ 2 = v * v ^ (C.p / 2) := by
  have h4 := C.p_mod_four
  rw [sqrtCand, ← pow_mul, ← pow_succ']
  congr 1; omega

/-- STATUS: For `p = 3 mod 4`, the square of `v^((p+1)/4)` is `v` exactly if `v` is a square. -/
theorem sqrtCand_sq_eq_iff (v : C.F) : sqrtCand v ^ 2 = v ↔ IsSquare v := by
  constructor
  · intro h; exact ⟨sqrtCand v, by rw [← sq, h]⟩
  · intro h
    by_cases hv : v = 0
    · rw [sqrtCand_sq, hv, zero_mul]
    · rw [sqrtCand_sq, (ZMod.euler_criterion C.p hv).1 h, mul_one]

/-- STATUS: If `v` is not a square, the square of `v^((p+1)/4)` is `-v`. -/
theorem sqrtCand_sq_of_not_isSquare {v : C.F} (h : ¬ IsSquare v) : sqrtCand v ^ 2 = -v := by
  have hv : v ≠ 0 := fun e => h (e ▸ IsSquare.zero)
  rcases ZMod.pow_div_two_eq_neg_one_or_one C.p hv with e | e
  · exact absurd ((ZMod.euler_criterion C.p hv).2 e) h
  · rw [sqrtCand_sq, e]; ring

/-- STATUS: `x` is the x-coordinate of a point exactly if `x^3 - 3x + b` is a square. -/
theorem exists_point_iff (x : C.F) : (∃ (P : C.Point) (y : C.F), IsAff P x y) ↔ IsSquare (rhs x) := by
  constructor
  · rintro ⟨P, y, h⟩; exact ⟨y, by rw [← sq, h.eqn, rhs]⟩
  · rintro ⟨y, h⟩
    obtain ⟨P, hP⟩ := exists_isAff_of_eqn (x := x) (y := y) (by rw [sq, ← h, rhs])
    exact ⟨P, y, hP⟩

end NistP.Curve
