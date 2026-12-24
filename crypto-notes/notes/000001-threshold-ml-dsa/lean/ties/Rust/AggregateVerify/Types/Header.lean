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

/-- [aggregate_verify::header::Version]
    Source: 'aggregate/verify/src/header.rs' -/
@[discriminant isize]
inductive header.Version where
| Tree : header.Version
| Level3 : header.Version
| Ring : header.Version
| Module : header.Version

/-- [aggregate_verify::header::Id]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Id := Array Std.U64 8#usize

/-- [aggregate_verify::header::Header]
    Source: 'aggregate/verify/src/header.rs' -/
structure header.Header where
  version : header.Version
  n : Std.U32
  lc : Std.U8
  ln : Std.U8
  words : alloc.vec.Vec Std.U64
  total : Std.U64
  id : header.Id

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::sigma::{closure}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Header.sigma.closure := header.Header

/-- [aggregate_verify::header::{aggregate_verify::header::Header}::open::{closure}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Header.open.closure := Unit

/-- [aggregate_verify::header::{aggregate_verify::header::Id}::to_bytes::{closure}]
    Source: 'aggregate/verify/src/header.rs' -/
@[reducible]
def _root_.aggregate_verify.header.Id.to_bytes.closure := header.Id

end aggregate_verify
