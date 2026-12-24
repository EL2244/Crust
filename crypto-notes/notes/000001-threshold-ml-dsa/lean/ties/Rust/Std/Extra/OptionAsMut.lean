import Aeneas
/-! # Option::as_mut -/
open Aeneas Aeneas.Std Result
/-- The content, and how a new content goes back. None stays None. -/
def core.option.Option.as_mut {T : Type} (o : Option T) : Result (Option T × (Option T → Option T)) :=
  ok (o, fun o' => match o, o' with | some _, some y => some y | _, _ => o)
