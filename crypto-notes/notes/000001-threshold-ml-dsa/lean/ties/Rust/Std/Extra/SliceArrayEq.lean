import Rust.Std.Funs
/-! # == between a slice and an array -/
open Aeneas Aeneas.Std Result
/-- Equal lengths and equal entries. -/
def Shared0Slice.Insts.CoreCmpPartialEqArray.eq {T U : Type} {N : Usize} (inst : core.cmp.PartialEq T U)
    (s : Slice T) (a : Std.Array U N) : Result Bool :=
  if s.val.length = a.val.length then core.cmp.listEq inst s.val a.val else ok false
