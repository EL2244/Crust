import Aeneas
/-! # reverse_bits at u32 -/
open Aeneas Aeneas.Std Result
/-- u32::reverse_bits: bit i goes to bit 31 - i. -/
def core.num.U32.reverse_bits (x : U32) : Result U32 := ok ⟨x.bv.reverse⟩
