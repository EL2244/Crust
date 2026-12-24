-- Written by code/translate.sh from the crate rime. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Rime.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime

variable [X : rime.Ext]

/-- [rime::clear_link::ClearSigner]
    Source: 'rime/src/clear_link.rs' -/
structure clear_link.ClearSigner where
  x : clear.ClearSigner

/-- [rime::host::Step]
    Source: 'rime/src/host.rs' -/
@[discriminant isize [1,2,3,4,5,6,7,8]]
inductive host.Step where
| Offer : host.Step
| Commit : host.Step
| Reveal : host.Step
| Sign : host.Step
| Respond : host.Step
| Pair : host.Step
| Attest : host.Step
| Accuse : host.Step

/-- [rime::link::Asked]
    Source: 'rime/src/link.rs' -/
structure link.Asked where
  due : Bool
  step : host.Step
  bytes : alloc.vec.Vec Std.U8
  head : Array Std.U8 64#usize

/-- [rime::link::Desk]
    Source: 'rime/src/link.rs' -/
structure link.Desk where
  gid : Array Std.U8 64#usize
  t : Std.Usize
  order : alloc.vec.Vec Std.U16
  handles : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  gone : Std.U16
  asked : alloc.vec.Vec link.Asked
  suspects : Std.U16

/-- [rime::link::Early]
    Source: 'rime/src/link.rs' -/
structure link.Early where
  «at» : Std.Usize
  value : alloc.vec.Vec Std.U8
  request : alloc.vec.Vec Std.U8

/-- [rime::open_link::OpenSigner]
    Source: 'rime/src/open_link.rs' -/
structure open_link.OpenSigner where
  x : session.Signer

/-- [rime::open_link::OpenRequest]
    Source: 'rime/src/open_link.rs' -/
structure open_link.OpenRequest where
  q : open.OpenRequest
  head : Array Std.U8 64#usize

/-- [rime::open_link::OpenPair]
    Source: 'rime/src/open_link.rs' -/
structure open_link.OpenPair where
  r : open_link.OpenRequest
  other : alloc.vec.Vec Std.U8

/-- [rime::open_link::OpenCoordinator]
    Source: 'rime/src/open_link.rs' -/
structure open_link.OpenCoordinator where
  d : link.Desk
  batch : Option judge.OpenSession
  counts : (Std.U64 × Std.U64)

end rime
