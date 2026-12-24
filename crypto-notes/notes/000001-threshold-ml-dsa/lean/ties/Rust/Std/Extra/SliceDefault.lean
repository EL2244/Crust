import Rust.Std.Funs
/-! # The default of a shared slice -/
open Aeneas Aeneas.Std Result
/-- The default of a shared slice is the empty slice. -/
def Shared0Slice.Insts.CoreDefaultDefault.default (T : Type) : Result (Slice T) := ok (.from [] (by simp))
