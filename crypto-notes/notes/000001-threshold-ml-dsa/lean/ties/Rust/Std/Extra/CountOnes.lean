import Rust.Std.Funs
/-! # count_ones at u32 -/
open Aeneas Aeneas.Std Result
/-- u32::count_ones: the number of set bits. -/
def core.num.U32.count_ones (x : U32) : Result U32 :=
  ok ⟨BitVec.ofNat 32 ((List.range 32).filter x.val.testBit).length⟩
