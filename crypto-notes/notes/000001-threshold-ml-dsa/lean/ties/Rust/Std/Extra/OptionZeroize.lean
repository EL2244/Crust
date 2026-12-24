import Rust.Std.Funs
/-! # zeroize on an Option -/
open Aeneas Aeneas.Std Result
/-- It clears the content and leaves None. -/
def core.option.Option.Insts.ZeroizeZeroize.zeroize {Z : Type} (inst : zeroize.Zeroize Z) : Option Z → Result (Option Z)
  | none => ok none
  | some x => do let _ ← inst.zeroize x; ok none
