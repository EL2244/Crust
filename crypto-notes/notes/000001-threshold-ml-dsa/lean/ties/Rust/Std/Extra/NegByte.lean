import Aeneas
/-! # wrapping_neg at u8 -/
open Aeneas Aeneas.Std Result
/-- The value that adds to x to give 0, modulo the width. -/
def core.num.U8.wrapping_neg (x : U8) : Result U8 := ok ⟨-x.bv⟩
