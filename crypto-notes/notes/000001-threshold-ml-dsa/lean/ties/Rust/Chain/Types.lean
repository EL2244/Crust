-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

/-- [chain_core::committee::Member]
    Source: 'core/src/committee.rs' -/
structure committee.Member where
  id : Array Std.U8 48#usize
  key : Array Std.U8 1952#usize

/-- [chain_core::committee::Committee]
    Source: 'core/src/committee.rs' -/
structure committee.Committee where
  members : alloc.vec.Vec committee.Member

/-- [chain_core::client::Client]
    Source: 'core/src/client.rs' -/
structure client.Client where
  length : Std.U64
  height : Std.U64
  domain : Array Std.U8 48#usize
  committee : chain_core.committee.Committee

/-- [chain_core::header::Header]
    Source: 'core/src/header.rs' -/
structure header.Header where
  height : Std.U64
  parent : Array Std.U8 48#usize
  domain : Array Std.U8 48#usize
  next : Array Std.U8 48#usize
  body : Array Std.U8 48#usize

/-- [chain_core::vote::Proposal]
    Source: 'core/src/vote.rs' -/
structure vote.Proposal where
  epoch : Std.U64
  view : Std.U64
  parent : Std.U64
  payload : alloc.vec.Vec Std.U8

/-- [chain_core::vote::Subject]
    Source: 'core/src/vote.rs' -/
@[discriminant isize]
inductive vote.Subject where
| Notarize : vote.Proposal → vote.Subject
| Nullify : Std.U64 → Std.U64 → vote.Subject
| Finalize : vote.Proposal → vote.Subject

end chain_core
