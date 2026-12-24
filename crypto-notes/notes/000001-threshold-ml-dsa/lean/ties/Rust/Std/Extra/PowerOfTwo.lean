import Rust.Std.Funs
/-! # ilog2 and is_power_of_two at u32 -/
open Aeneas Aeneas.Std Result
/-- u32::ilog2: the place of the highest set bit. It panics at zero. -/
def core.num.U32.ilog2 (x : U32) : Result U32 := if x.val = 0 then fail .panic else ok ⟨BitVec.ofNat 32 x.val.log2⟩
/-- u32::is_power_of_two: exactly one bit is set. -/
def core.num.U32.is_power_of_two (x : U32) : Result Bool := ok (decide (x.val = 2 ^ x.val.log2))
