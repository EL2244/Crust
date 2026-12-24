import Aeneas
import Mathlib.Data.Nat.Sqrt
/-! # isqrt at u128 -/
open Aeneas Aeneas.Std Result
/-- u128::isqrt: the largest number whose square is at most x. -/
def core.num.U128.isqrt (x : U128) : Result U128 := ok ⟨BitVec.ofNat 128 (Nat.sqrt x.val)⟩
