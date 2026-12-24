-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Field
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::messages::Row]
    Source: 'aggregate/verify/src/messages.rs' -/
structure messages.Row where
  bits : alloc.vec.Vec (field.E 4#usize)
  words : Array (field.E 4#usize) 27#usize

/-- [aggregate_verify::messages::MessageList]
    Source: 'aggregate/verify/src/messages.rs' -/
structure messages.MessageList where
  count : Std.Usize
  code : alloc.vec.Vec Std.U64
  starts : alloc.vec.Vec Std.Usize
  most : Std.Usize
  mixed : Bool

/-- [aggregate_verify::messages::Part]
    Source: 'aggregate/verify/src/messages.rs' -/
structure messages.Part where
  list : Std.Usize
  spare : Std.Usize
  high : alloc.vec.Vec (field.E 4#usize)

end aggregate_verify
