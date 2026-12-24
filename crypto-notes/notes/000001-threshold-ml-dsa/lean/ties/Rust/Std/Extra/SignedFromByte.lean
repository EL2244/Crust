import Aeneas
/-! # i32::from on u8 -/
open Aeneas Aeneas.Std Result
/-- The same number in the wider type. -/
def I32.Insts.CoreConvertFromU8.from (x : U8) : Result I32 := ok (UScalar.hcast .I32 x)
