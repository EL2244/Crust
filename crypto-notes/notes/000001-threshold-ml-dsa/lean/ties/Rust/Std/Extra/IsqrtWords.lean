import Aeneas
import Mathlib.Data.Nat.Sqrt
/-! # isqrt at u64 and usize -/
open Aeneas Aeneas.Std Result
/-- u64::isqrt: the square root, rounded down. -/
def core.num.U64.isqrt (x : U64) : Result U64 := ok ⟨BitVec.ofNat 64 (Nat.sqrt x.val)⟩
/-- usize::isqrt: the square root, rounded down. -/
def core.num.Usize.isqrt (x : Usize) : Result Usize := ok ⟨BitVec.ofNat _ (x.val.sqrt)⟩
