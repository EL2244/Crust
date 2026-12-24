import Aeneas
/-! # cmp on options -/
open Aeneas Aeneas.Std Result
/-- cmp on options: no value lies below each value. -/
def core.option.Option.Insts.CoreCmpOrd.cmp {T : Type} (inst : core.cmp.Ord T) : Option T → Option T → Result Ordering
  | none, none => ok .eq
  | none, some _ => ok .lt
  | some _, none => ok .gt
  | some x, some y => inst.cmp x y
