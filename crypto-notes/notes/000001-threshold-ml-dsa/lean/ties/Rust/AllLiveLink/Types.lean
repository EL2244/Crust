-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.AllLive.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

variable [X : Ext]

/-- [all_live::link::Signer]
    Source: 'all-live/src/link.rs' -/
structure link.Signer where
  inner : party.Signer

/-- [all_live::link::Flagged]
    Source: 'all-live/src/link.rs' -/
structure link.Flagged where
  inner : party.Flagged
  session : Array Std.U8 64#usize

/-- [all_live::link::Session]
    Source: 'all-live/src/link.rs' -/
structure link.Session where
  inner : coordinator.Session
  session : Array Std.U8 64#usize
  step : Std.U8
  list : alloc.vec.Vec Std.U8

end all_live
