import Aeneas
/-! # The operator != on boxes -/
open Aeneas Aeneas.Std Result
/-- != on boxes compares the values. -/
def Box.Insts.CoreCmpPartialEqBox.ne {T : Type} (_ : Type) (inst : core.cmp.PartialEq T T) (a b : T) : Result Bool := inst.ne a b
