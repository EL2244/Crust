-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.RimeEarned.Types
import Rust.RimeEarned.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::session::relayed]:
    Source: 'rime-earned/src/session.rs' -/
def _root_.rime_earned.session.relayed
  {T : Type} (result : core.result.Result T Abort) :
  Result (core.result.Result T Abort)
  := do
  match result with
  | core.result.Result.Ok _ => ok result
  | core.result.Result.Err a =>
    match a with
    | Abort.Malformed => ok result
    | Abort.Coordinator => ok result
    | Abort.Party _ => ok (core.result.Result.Err Abort.Coordinator)
    | Abort.Nobody => ok result
    | Abort.Stale => ok result
    | Abort.Waited => ok result
    | Abort.Fault => ok result
    | Abort.Check => ok result
    | Abort.Refused => ok result

end rime_earned
