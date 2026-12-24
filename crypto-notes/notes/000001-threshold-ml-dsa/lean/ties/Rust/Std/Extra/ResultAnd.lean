import Aeneas
/-! # Result::and -/
open Aeneas Aeneas.Std
def core.result.Result.and {T E U : Type} : core.result.Result T E → core.result.Result U E → Aeneas.Std.Result (core.result.Result U E)
  | .Ok _, y => .ok y
  | .Err x, _ => .ok (.Err x)
