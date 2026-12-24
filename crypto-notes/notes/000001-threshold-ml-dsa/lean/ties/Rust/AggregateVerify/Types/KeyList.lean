-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.ApiPublicKey
import Rust.AggregateVerify.Types.Header
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::key_list::Salt]
    Source: 'aggregate/verify/src/key_list.rs' -/
@[discriminant isize]
inductive key_list.Salt where
| Drawn : Array Std.U8 56#usize → key_list.Salt
| Hashed : key_list.Salt

/-- [aggregate_verify::key_list::ListError]
    Source: 'aggregate/verify/src/key_list.rs' -/
@[discriminant isize]
inductive key_list.ListError where
| Empty : key_list.ListError
| TooMany : key_list.ListError
| Duplicate : Std.Usize → Std.Usize → key_list.ListError
| Weights : key_list.ListError
| SameAddress : Std.Usize → Std.Usize → key_list.ListError
| Short : Std.Usize → key_list.ListError
| OtherHeader : key_list.ListError
| SaltKind : key_list.ListError

/-- [aggregate_verify::key_list::Inner]
    Source: 'aggregate/verify/src/key_list.rs' -/
structure key_list.Inner where
  header : aggregate_verify.header.Header
  keys : alloc.vec.Vec api.public_key.PublicKey
  index : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U64))

/-- [aggregate_verify::key_list::KeyList]
    Source: 'aggregate/verify/src/key_list.rs' -/
@[reducible]
def _root_.aggregate_verify.key_list.KeyList := alloc.sync.Arc key_list.Inner

/-- [aggregate_verify::key_list::rebuild_with::{closure}]
    Source: 'aggregate/verify/src/key_list.rs' -/
@[reducible]
def _root_.aggregate_verify.key_list.rebuild_with.closure (R : Type) := Array Std.U64 7#usize

/-- [aggregate_verify::key_list::Checked]
    Source: 'aggregate/verify/src/key_list.rs' -/
structure key_list.Checked where
  id : header.Id
  message : api.message.Message
  index : Std.U32
  sig : Array Std.U8 3309#usize

end aggregate_verify
