import Aeneas
/-! # count_ones at usize -/
open Aeneas Aeneas.Std Result
/-- usize::count_ones: the number of set bits. -/
def core.num.Usize.count_ones (x : Usize) : Result U32 :=
  ok ⟨BitVec.ofNat 32 ((List.range System.Platform.numBits).filter x.val.testBit).length⟩
