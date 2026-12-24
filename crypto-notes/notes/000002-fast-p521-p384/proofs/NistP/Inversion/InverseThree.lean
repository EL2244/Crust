import NistP.Inversion.InverseCurves
import NistP.Inversion.CountThree

/-!
# Inversion with the rule of period three
-/
namespace NistP.Inversion

/-- STATUS: Modulo the prime of P-521, any `b` blocks of `N` steps of the rule of period three with
`N b ≥ 1377` (27 blocks of 51) return the canonical inverse of `0 ≤ x < p`, and 0 for 0
(`w = -1/p` modulo `2^(N+j)`). -/
theorem inverse_three_p521 {N j b : Nat} (hn : 1377 ≤ N * b) {w x : Int}
    (hw : (2 : Int) ^ (N + j) ∣ w * P521.p + 1) (h0 : 0 ≤ x) (hx : x < P521.p) :
    inverse periodThree P521.p w N j b x = ((x : P521.F)⁻¹).val :=
  inverse_prime periodThree (by decide +kernel) hw h0 hx fun hc =>
    periodThree_521_unit (.of_le (by decide +kernel) h0 hx.le (by decide +kernel)) hc hn

/-- STATUS: Modulo the prime of P-384 the same holds for `N b ≥ 1014` (20 blocks of 51). -/
theorem inverse_three_p384 {N j b : Nat} (hn : 1014 ≤ N * b) {w x : Int}
    (hw : (2 : Int) ^ (N + j) ∣ w * P384.p + 1) (h0 : 0 ≤ x) (hx : x < P384.p) :
    inverse periodThree P384.p w N j b x = ((x : P384.F)⁻¹).val :=
  inverse_prime periodThree (by decide +kernel) hw h0 hx fun hc =>
    periodThree_384_unit (.of_le (by decide +kernel) h0 hx.le (by decide +kernel)) hc hn

example : inverse periodThree 101 147 6 2 4 7 = 29 := by decide +kernel

end NistP.Inversion
