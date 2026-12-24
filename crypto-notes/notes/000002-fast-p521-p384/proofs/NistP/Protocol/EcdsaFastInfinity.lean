import NistP.Protocol.EcdsaFast
import NistP.Spec.Facts

/-!
# When the second chain of the comparison of x-coordinates is at infinity
-/
namespace NistP.Curve
open PublicInput
variable {C : Curve}

private theorem twist_of_smul_eq_zero {v : ℤ} (hv : ¬ (C.n : ℤ) ∣ v) {x f : C.F} (hf : f = PublicInput.rhs (-3 : C.F) C.b x)
    {T : PtF (-3 : C.F) C.b f} (hT : IsAff T (f * x) (f ^ 2)) (h : v • T = 0) : ∃ S : C.Twist, S ≠ 0 ∧ v • S = 0 := by
  have sq : ¬ IsSquare f := fun k =>
    let ⟨X, y, a⟩ := (exists_point_iff_isSquare C.two_ne_zero' (rhs_ne_zero C x)).2 (hf ▸ k)
    not_abscissa_of_smul_eq_zero hv hf hT h X ⟨y, a⟩
  obtain ⟨e⟩ := twist_of_not_isSquare (a := (-3 : C.F)) (b := C.b) (by rw [ZMod.card]; exact C.p_mod_four) sq
  exact ⟨e.symm T, by simpa using hT.ne_zero, by rw [← map_zsmul, h, map_zero]⟩

private theorem smul_eq_zero_of_prime {q : ℕ} (hq : q.Prime) (h : q ∣ C.twistOrder) (h0 : C.twistOrder ≠ 0) :
    ∃ (x f : C.F) (T : PtF (-3 : C.F) C.b f),
      f = PublicInput.rhs (-3 : C.F) C.b x ∧ IsAff T (f * x) (f ^ 2) ∧ (q : ℤ) • T = 0 := by
  have := Fact.mk hq
  have := Nat.finite_of_card_ne_zero (C.card_twist ▸ h0)
  obtain ⟨S, o⟩ := exists_prime_addOrderOf_dvd_card' (G := C.Twist) q (C.card_twist ▸ h)
  obtain ⟨x, y, a⟩ := exists_isAff (P := S) (by rintro rfl; exact hq.one_lt.ne (by simpa using o))
  have y0 : y ≠ 0 := right_ne_zero_of_mul (twist_two_mul_y_ne_zero a)
  have e1 : (-3 : C.F) * (-y ^ 2) ^ 2 = -3 * y ^ 4 := by ring
  have e2 : (C.b : C.F) * (-y ^ 2) ^ 3 = -(C.b : C.F) * y ^ 6 := by ring
  refine ⟨-x, -y ^ 2, scaleEquiv y0 e1 e2 S, by rw [PublicInput.rhs]; linear_combination -a.eqn, ?_, ?_⟩
  · convert scaleEquiv_isAff y0 e1 e2 a using 1 <;> ring
  · rw [← map_zsmul, addOrderOf_dvd_iff_zsmul_eq_zero.1 (by rw [o]), map_zero]

/-- STATUS: On P-384 the case of `not_abscissa_of_smul_eq_zero` does not occur for `|v| ≤ 2^384`: the order of `T` is `n` or the
order of the twist, a prime above `2^384`. -/
theorem smul_scaled_ne_zero384 {v : ℤ} (hv : ¬ (P384.n : ℤ) ∣ v) (hs : v.natAbs ≤ 2 ^ 384) {x f : P384.F}
    (hf : f = PublicInput.rhs (-3 : P384.F) P384.b x) {T : PtF (-3 : P384.F) P384.b f} (hT : IsAff T (f * x) (f ^ 2)) :
    v • T ≠ 0 := fun h => by
  obtain ⟨S, s0, e⟩ := twist_of_smul_eq_zero hv hf hT h
  obtain ⟨o, big⟩ := P384.addOrderOf_twist s0
  have d := Int.natCast_dvd.1 (addOrderOf_dvd_iff_zsmul_eq_zero.2 e)
  exact (hs.trans_lt (big.trans_eq o.symm)).not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 fun z => hv (z ▸ dvd_zero _)) d)

/-- STATUS: On P-521 the case of `not_abscissa_of_smul_eq_zero` occurs, for instance with `v = 5`. -/
theorem exists_smul_scaled_eq_zero521 : ¬ (P521.n : ℤ) ∣ (5 : ℕ) ∧ ∃ (x f : P521.F) (T : PtF (-3 : P521.F) P521.b f),
    f = PublicInput.rhs (-3 : P521.F) P521.b x ∧ IsAff T (f * x) (f ^ 2) ∧ ((5 : ℕ) : ℤ) • T = 0 :=
  ⟨by decide +kernel, smul_eq_zero_of_prime Nat.prime_five (by decide +kernel) (by decide +kernel)⟩

end NistP.Curve
