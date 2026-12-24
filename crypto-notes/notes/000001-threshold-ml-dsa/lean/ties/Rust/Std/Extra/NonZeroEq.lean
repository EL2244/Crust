import Rust.Std.Extra.NonZeroMore
/-! # == and != on NonZero -/
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
def core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq {T Inner : Type}
    (inst : core.num.nonzero.ZeroablePrimitive T Inner) (i : core.cmp.PartialEq T T)
    (x y : core.num.nonzero.NonZero T Inner) : Result Bool := i.eq (inst.read x) (inst.read y)
def core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.ne {T Inner : Type}
    (inst : core.num.nonzero.ZeroablePrimitive T Inner) (i : core.cmp.PartialEq T T)
    (x y : core.num.nonzero.NonZero T Inner) : Result Bool := i.ne (inst.read x) (inst.read y)
