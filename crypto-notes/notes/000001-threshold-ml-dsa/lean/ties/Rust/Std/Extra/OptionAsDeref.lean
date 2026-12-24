import Aeneas
/-! # Option::as_deref -/
open Aeneas Aeneas.Std Result
/-- as_deref follows the content, if there is one. -/
def core.option.Option.as_deref {T U : Type} (inst : core.ops.deref.Deref T U) : Option T → Result (Option U)
  | none => ok none
  | some x => do let y ← inst.deref x; ok (some y)
