import Rust.Std.Types
/-! # == and != on Arc -/
open Aeneas Aeneas.Std Result
/-- == on shared values compares the values. -/
def alloc.sync.Arc.Insts.CoreCmpPartialEqArc.eq {T : Type} (_ : Type) (inst : core.cmp.PartialEq T T)
    (a b : alloc.sync.Arc T) : Result Bool := inst.eq a.val b.val
/-- != on shared values compares the values. -/
def alloc.sync.Arc.Insts.CoreCmpPartialEqArc.ne {T : Type} (_ : Type) (inst : core.cmp.PartialEq T T)
    (a b : alloc.sync.Arc T) : Result Bool := inst.ne a.val b.val
