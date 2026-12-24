import NistP.Spec.P384
import NistP.Scalar.WindowGroup

/-! # Small facts that the models share -/
namespace NistP

theorem Curve.natCast_ne_zero (C : Curve) {m : ℕ} (h0 : 0 < m) (h : m < 2 ^ 255) : (m : C.F) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  have : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by omega) (by have := C.bits_large; omega)
  exact Nat.not_dvd_of_pos_of_lt h0 (h.trans_le (this.trans C.p_lower.le))

theorem Curve.two_ne' (C : Curve) : (2 : C.F) ≠ 0 := by exact_mod_cast C.natCast_ne_zero (m := 2) (by omega) (by norm_num)

theorem Curve.three_ne' (C : Curve) : (3 : C.F) ≠ 0 := by exact_mod_cast C.natCast_ne_zero (m := 3) (by omega) (by norm_num)

theorem two_ne384 : (2 : P384.F) ≠ 0 := P384.two_ne'

theorem three_ne384 : (3 : P384.F) ≠ 0 := P384.three_ne'

theorem AddOk.sgn_smul {G : Type*} [AddCommGroup G] {A B : G} (h : AddOk A B) (s : Bool) :
    AddOk (sgn s • A) (sgn s • B) := by
  cases s
  · simpa [sgn] using h
  · simpa [sgn] using h.neg_left.neg_right

/-- Small multiples of a finite point are finite. -/
theorem Curve.small_smul_ne (C : Curve) {P : C.Point} (hP : P ≠ 0) {m : ℤ} (h0 : 0 < m) (h : m < 2 ^ 255) :
    m • P ≠ 0 := by
  rw [Ne, C.zsmul_eq_zero_iff hP]
  have : 2 ^ 255 ≤ 2 ^ (C.bits - 1) := Nat.pow_le_pow_right (by omega) (by have := C.bits_large; omega)
  have : ((2 ^ 255 : ℕ) : ℤ) < C.n := by exact_mod_cast this.trans_lt C.n_lower
  intro hd
  have := Int.le_of_dvd h0 hd
  push_cast at *; omega

end NistP
