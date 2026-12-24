import Rust.Std.Models
/-! # as_bytes, Clone and == of String -/
open Aeneas Aeneas.Std Result
/-- String::as_bytes: the string's bytes in UTF-8. -/
def alloc.string.String.as_bytes (s : String) : Result (Slice U8) := ok (Rust.toStr s)
/-- A string's clone is the same string. -/
def alloc.string.String.Insts.CoreCloneClone.clone (s : String) : Result String := ok s
/-- == on strings. -/
def alloc.string.String.Insts.CoreCmpPartialEqString.eq (a b : String) : Result Bool := ok (decide (a = b))
