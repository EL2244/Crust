import Rust.Std.Funs
/-! # wrapping_neg at i64 and i128 -/
open Aeneas Aeneas.Std Result
/-- The value that adds to x to give 0, modulo the width. -/
def core.num.I64.wrapping_neg (x : I64) : Result I64 := ok ⟨-x.bv⟩
def core.num.I128.wrapping_neg (x : I128) : Result I128 := ok ⟨-x.bv⟩
