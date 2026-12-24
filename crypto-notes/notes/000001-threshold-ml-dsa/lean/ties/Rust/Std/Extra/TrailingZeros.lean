import Rust.Std.Funs
/-! # trailing_zeros at usize and u32 -/
open Aeneas Aeneas.Std Result
/-- usize::trailing_zeros: the place of the lowest set bit, or the number of bits if none is set. -/
def core.num.Usize.trailing_zeros (x : Usize) : Result U32 :=
  ok ⟨.ofNat 32 ((List.range System.Platform.numBits).findIdx x.val.testBit)⟩
/-- u32::trailing_zeros, the same on 32 bits. -/
def core.num.U32.trailing_zeros (x : U32) : Result U32 := ok ⟨.ofNat 32 ((List.range 32).findIdx x.val.testBit)⟩
