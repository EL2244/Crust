import Fips204.Statement.Algorithms
/-! # The test on listed public keys

It is no part of FIPS 204. Since 2^13 * 1023 = q - 1, anyone signs under a key whose coefficients of t1 are all 0 or 1023. -/
namespace Refine.Mldsa
open Fips204

/-- The number of coefficients that are 0 or 1023. -/
def ends (a : R) : ℕ := a.toList.countP fun v => v = 0 ∨ v = 1023
/-- The key has the length of its set, and at most 96 coefficients of t1 are 0 or 1023. -/
def Filled (p : Params) (pk : Bytes) : Prop := pk.length = p.pkLen ∧ ((pkDecode p pk).2.toList.map ends).sum ≤ 96
instance (p : Params) (pk : Bytes) : Decidable (Filled p pk) := inferInstanceAs (Decidable (_ ∧ _))

end Refine.Mldsa
