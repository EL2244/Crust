-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Types.ApiMessage
import Rust.AggregateVerify.Types.ApiNeed
import Rust.AggregateVerify.Types.Messages
import Rust.AggregateVerify.Types.PairList
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

/-- [aggregate_verify::forms::two_layer::Picked]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[discriminant isize]
inductive forms.two_layer.Picked where
| Whole : pair_list.PairList → forms.two_layer.Picked
| Own : messages.MessageList → forms.two_layer.Picked

/-- [aggregate_verify::forms::two_layer::Asked]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
@[discriminant isize]
inductive forms.two_layer.Asked where
| One : api.message.Message → api.need.Need → forms.two_layer.Asked
| PairLists : Slice pair_list.PairList → forms.two_layer.Asked

/-- [aggregate_verify::forms::two_layer::Entry]
    Source: 'aggregate/verify/src/forms/two_layer.rs' -/
structure forms.two_layer.Entry where
  shard : Std.U8
  pair_list : Std.Usize
  bits : alloc.vec.Vec Std.U64
  count : Std.Usize

end aggregate_verify
