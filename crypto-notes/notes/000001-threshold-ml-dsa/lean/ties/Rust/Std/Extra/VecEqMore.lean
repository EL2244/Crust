import Rust.Std.Extra.MixedEq
/-! # Two more comparisons of a vector -/
open Aeneas Aeneas.Std Result
def alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Array.eq {T U : Type} (_ : Type) {N : Usize} (inst : core.cmp.PartialEq T U)
    (x : alloc.vec.Vec T) (y : Std.Array U N) : Result Bool := core.cmp.sameList inst x.val y.val
def alloc.vec.Vec.Insts.CoreCmpPartialEqSlice.ne {T U : Type} (_ : Type) (inst : core.cmp.PartialEq T U)
    (x : alloc.vec.Vec T) (z : Slice U) : Result Bool := (!·) <$> core.cmp.sameList inst x.val z.val
