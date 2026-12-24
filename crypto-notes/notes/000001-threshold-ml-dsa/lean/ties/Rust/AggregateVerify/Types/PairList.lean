-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.Messages
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::pair_list::Inner]
    Source: 'aggregate/verify/src/pair_list.rs' -/
structure pair_list.Inner where
  indices : alloc.vec.Vec Std.U32
  messages : aggregate_verify.messages.MessageList

/-- [aggregate_verify::pair_list::PairList]
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[reducible]
def _root_.aggregate_verify.pair_list.PairList := alloc.sync.Arc pair_list.Inner

/-- [aggregate_verify::pair_list::BadPairList]
    Source: 'aggregate/verify/src/pair_list.rs' -/
@[reducible]
def _root_.aggregate_verify.pair_list.BadPairList := Unit

end aggregate_verify
