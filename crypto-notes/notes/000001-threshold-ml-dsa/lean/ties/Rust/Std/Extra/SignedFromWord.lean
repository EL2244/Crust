import Aeneas
/-! # i128::from on u64 -/
open Aeneas Aeneas.Std Result
/-- The same number in the wider type. -/
def I128.Insts.CoreConvertFromU64.from (x : U64) : Result I128 := ok (UScalar.hcast .I128 x)
