import Rust.Std.Extra.MixedEq
/-! # != between a slice and a Vec -/
open Aeneas Aeneas.Std Result
def Shared0Slice.Insts.CoreCmpPartialEqVec.ne {T U : Type} (_ : Type) (inst : core.cmp.PartialEq T U) (s : Slice T)
    (v : alloc.vec.Vec U) : Result Bool := do let b ← core.cmp.sameList inst s.val v.val; ok (!b)
