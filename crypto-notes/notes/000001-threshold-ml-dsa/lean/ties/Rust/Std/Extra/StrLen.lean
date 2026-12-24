import Rust.Std.Funs
/-! # str::len -/
open Aeneas Aeneas.Std Result
/-- str::len: the number of bytes. -/
def core.str.Str.len (s : Str) : Result Usize := ok (Slice.len (show Slice U8 from s))
