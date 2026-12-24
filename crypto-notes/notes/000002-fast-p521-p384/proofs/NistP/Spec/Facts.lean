import NistP.Spec.P521
import NistP.Spec.P384
import NistP.Spec.Twist

/-!
# The quadratic twists of P-521 and P-384

The cofactors agree with the table in "On the Existence and Construction of Very Strong Elliptic
Curves" (ePrint 2025/1751).
-/
namespace NistP

/-- A point whose order divides `h q`, with `q` prime, and which `h` does not kill, has order a
multiple of `q`. -/
theorem prime_dvd_addOrderOf {G : Type*} [AddGroup G] {T : G} {h q : ℕ} (hq : q.Prime)
    (h0 : (h * q) • T = 0) (h1 : h • T ≠ 0) : q ∣ addOrderOf T := by
  by_contra hn
  have hc : Nat.Coprime (addOrderOf T) q := ((Nat.Prime.coprime_iff_not_dvd hq).2 hn).symm
  exact h1 (addOrderOf_dvd_iff_nsmul_eq_zero.1
    (hc.dvd_of_dvd_mul_right (addOrderOf_dvd_iff_nsmul_eq_zero.2 h0)))

namespace P384

theorem twistOrder_eq : P384.twistOrder = twistPrime384 := by decide +kernel

/-- STATUS: The order of the quadratic twist of P-384 is prime. -/
theorem twistOrder_prime : P384.twistOrder.Prime := twistOrder_eq ▸ ecpp_sound certTwist384_ok

/-- Every finite point of the twist of P-384 has this prime order, which is above `2 ^ 384`. -/
theorem addOrderOf_twist {T : P384.Twist} (h : T ≠ 0) :
    addOrderOf T = P384.twistOrder ∧ 2 ^ 384 < P384.twistOrder :=
  have := Fact.mk twistOrder_prime
  ⟨addOrderOf_eq_prime (P384.twistOrder_smul T) h, by decide +kernel⟩

/-- STATUS: The 3-division polynomial of P-384 has no root in `F_p`. -/
theorem psi3_ne_zero (x : P384.F) : 3 * x ^ 4 - 18 * x ^ 2 + 12 * P384.b * x - 9 ≠ 0 :=
  Curve.psi3_ne_zero (by decide +kernel) x

end P384

namespace P521

/-- STATUS: The order of the quadratic twist of P-521 is `5 · 7 · 69697531 · 635884237 · q` with all
five factors prime and `q` of 461 bits. -/
theorem twistOrder_eq :
    P521.twistOrder = 5 * 7 * 69697531 * 635884237 * twistPrime521 ∧
      Nat.Prime 5 ∧ Nat.Prime 7 ∧ Nat.Prime 69697531 ∧ Nat.Prime 635884237 ∧
      twistPrime521.Prime ∧ 2 ^ 460 < twistPrime521 ∧ twistPrime521 < 2 ^ 461 :=
  ⟨by decide +kernel, Nat.prime_five, by decide +kernel,
    ecpp_sound (r := 182) (l := [(67124729, 42030420, 22751460, 33287)]) (by decide +kernel),
    ecpp_sound (r := 26)
      (l := [(605687232, 341515916, 487875532, 52697), (31041, 21641, 34632, 709)])
      (by decide +kernel),
    ecpp_sound certTwist521_ok, by decide +kernel, by decide +kernel⟩

/-- A point of the twist of P-521 lies in the subgroup of order `5 · 7 · 69697531 · 635884237`, or
its order is a multiple of the large prime. -/
theorem addOrderOf_twist (T : P521.Twist) :
    (5 * 7 * 69697531 * 635884237) • T = 0 ∨ twistPrime521 ∣ addOrderOf T :=
  or_iff_not_imp_left.2 fun h => prime_dvd_addOrderOf twistOrder_eq.2.2.2.2.2.1
    (twistOrder_eq.1 ▸ P521.twistOrder_smul T) h

/-- STATUS: The 3-division polynomial of P-521 has no root in `F_p`. -/
theorem psi3_ne_zero (x : P521.F) : 3 * x ^ 4 - 18 * x ^ 2 + 12 * P521.b * x - 9 ≠ 0 :=
  Curve.psi3_ne_zero (by decide +kernel) x

end P521
end NistP
