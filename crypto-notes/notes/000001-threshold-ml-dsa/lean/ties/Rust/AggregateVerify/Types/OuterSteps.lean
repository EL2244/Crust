-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.OuterEmbed
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::outer::steps::Batch]
    Source: 'aggregate/verify/src/outer/steps.rs' -/
structure outer.steps.Batch where
  delta : alloc.vec.Vec subfield.S2
  rx : alloc.vec.Vec subfield.S2
  rs : alloc.vec.Vec subfield.S2
  lam : outer.embed.Lam
  ts : alloc.vec.Vec subfield.S2
  m : alloc.vec.Vec subfield.S2
  claim : subfield.S2

/-- [aggregate_verify::outer::steps::Claimed]
    Source: 'aggregate/verify/src/outer/steps.rs' -/
structure outer.steps.Claimed where
  «class» : Std.U8
  id : Array Std.U64 8#usize
  ty : Std.U32
  stmt : Slice Std.U64

end aggregate_verify
