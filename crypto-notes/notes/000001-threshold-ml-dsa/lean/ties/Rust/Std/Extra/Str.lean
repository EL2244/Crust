import Rust.Std.Funs
/-! # Strings -/
open Aeneas Aeneas.Std Result

/-- str::is_empty: the string has no byte. -/
def core.str.Str.is_empty (s : Str) : Result Bool := ok (decide ((show Slice U8 from s).val = []))
