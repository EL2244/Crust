-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.Header
import Rust.AggregateVerify.Types.PairList
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::signers::Signed]
    Source: 'aggregate/verify/src/signers.rs' -/
@[discriminant isize]
inductive signers.Signed where
| One : api.message.Message → signers.Signed
| Pairs : pair_list.PairList → signers.Signed

/-- [aggregate_verify::signers::Signers]
    Source: 'aggregate/verify/src/signers.rs' -/
structure signers.Signers where
  id : header.Id
  signed : signers.Signed
  bits : alloc.vec.Vec Std.U64
  weight : Std.U64
  total : Std.U64

/-- [aggregate_verify::signers::{aggregate_verify::signers::Signers}::pairs::{closure}]
    Source: 'aggregate/verify/src/signers.rs' -/
@[reducible]
def _root_.aggregate_verify.signers.Signers.pairs.closure := signers.Signers

end aggregate_verify
