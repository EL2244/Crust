import Aeneas
/-! # unsigned_abs at i16 -/
open Aeneas Aeneas.Std Result
/-- i16::unsigned_abs: the size, which always fits. -/
def core.num.I16.unsigned_abs (x : I16) : Result U16 := ok ⟨BitVec.ofNat 16 x.val.natAbs⟩
