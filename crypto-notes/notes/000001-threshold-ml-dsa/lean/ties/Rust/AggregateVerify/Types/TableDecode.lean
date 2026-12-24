-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::table::decode::coder::Rd]
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
structure table.decode.coder.Rd (S : Type) where
  s : S

/-- Trait declaration: [aggregate_verify::table::decode::coder::Src]
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
structure table.decode.coder.Src (Self : Type) where
  byte : Self → Std.Usize → Std.Usize → Result ((core.result.Result Std.U8
    base.Error) × Self)
  left : Self → Result Std.Usize

/-- [aggregate_verify::table::decode::coder::Coded]
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
structure table.decode.coder.Coded where
  body : Slice Std.U8
  pos : Std.Usize
  offset : Std.U32
  width : Std.U32
  probs : alloc.vec.Vec Std.U16
  n : Std.Usize
  done : Std.Usize
  out : Option (alloc.vec.Vec Std.U8)

/-- [aggregate_verify::table::decode::coder::Plain]
    Source: 'aggregate/verify/src/table/decode/coder.rs' -/
structure table.decode.coder.Plain where
  b : Slice Std.U8
  i : Std.Usize

/-- [aggregate_verify::table::decode::walk::Walk]
    Source: 'aggregate/verify/src/table/decode/walk.rs' -/
structure table.decode.walk.Walk where
  keys : alloc.vec.Vec (Array Std.U64 11#usize)
  near : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)
  far : alloc.vec.Vec (Std.I64 × Std.I64 × Std.I64)
  r0 : Std.I64
  off : Std.I64

end aggregate_verify
