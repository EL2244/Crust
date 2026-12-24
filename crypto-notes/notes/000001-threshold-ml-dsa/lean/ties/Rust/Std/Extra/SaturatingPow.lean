import Rust.Std.Funs
/-! # saturating_pow at usize -/
open Aeneas Aeneas.Std Result
/-- usize::saturating_pow: the power, or the largest number if it does not fit. -/
def core.num.Usize.saturating_pow (x : Usize) (n : U32) : Result Usize := UScalar.tryMk .Usize (min (x.val ^ n.val) Usize.max)
