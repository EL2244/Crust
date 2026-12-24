-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::oracle::plain::Chain]
    Source: 'aggregate/verify/src/oracle/plain.rs' -/
structure oracle.plain.Chain where
  key : Array Std.U64 8#usize
  «class» : Std.U8
  round : Std.U16
  cv : Array Std.U64 8#usize
  «open» : alloc.vec.Vec Std.U64
  last : alloc.vec.Vec Std.U8
  out : Array Std.U64 8#usize
  block : Std.U32
  read : Std.Usize
  fresh : Bool

end aggregate_verify
