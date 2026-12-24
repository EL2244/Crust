import Rust.Std.Funs
/-! # wrapping_neg at i16 -/
open Aeneas Aeneas.Std Result
/-- The value that adds to x to give 0, modulo the width. -/
def core.num.I16.wrapping_neg (x : I16) : Result I16 := ok ⟨-x.bv⟩
