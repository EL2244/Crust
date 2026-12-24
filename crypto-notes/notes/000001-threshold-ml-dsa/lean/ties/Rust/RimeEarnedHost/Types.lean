-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.RimeEarned.Funs
import Rust.RimeEarnedHeld.Funs
import Rust.RimeEarnedSession.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::host::State]
    Source: 'rime-earned/src/host.rs' -/
@[discriminant isize]
inductive host.State where
| Committed : session.Committed → host.State
| Opened : session.Opened → host.State
| Refined : session.Refined → host.State
| Revealed : session.Revealed → host.State
| Flagged : session.Flagged → host.State
| Ended : host.State

/-- Trait declaration: [rime_earned::host::Filed]
    Source: 'rime-earned/src/host.rs' -/
structure host.Filed (Self : Type) where
  state : Self → Result host.State

/-- [rime_earned::host::Slot]
    Source: 'rime-earned/src/host.rs' -/
structure host.Slot where
  account : Array Std.U8 32#usize
  gid : Array Std.U8 64#usize
  cm : Array Std.U8 64#usize
  touched : Std.U64
  set : Std.U64
  message : Option (Array Std.U8 64#usize)
  state : host.State
  replies : alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))

/-- [rime_earned::host::Gone]
    Source: 'rime-earned/src/host.rs' -/
@[discriminant isize]
inductive host.Gone where
| Message : Array Std.U8 64#usize → Array Std.U8 64#usize → host.Gone
| Set : Array Std.U8 64#usize → Std.U64 → host.Gone
| Handle : Array Std.U8 32#usize → Array Std.U8 64#usize → host.Gone
| Before : Std.U64 → host.Gone

/-- [rime_earned::host::Caller]
    Source: 'rime-earned/src/host.rs' -/
structure host.Caller where
  account : Array Std.U8 32#usize
  rations : alloc.vec.Vec ((Array Std.U8 128#usize) × Std.U64)
  files : alloc.vec.Vec file.File

/-- [rime_earned::host::Limits]
    Source: 'rime-earned/src/host.rs' -/
structure host.Limits where
  accounts : Std.Usize
  sessions : Std.Usize
  files : Std.Usize
  bytes : Std.Usize

/-- [rime_earned::host::Host]
    Source: 'rime-earned/src/host.rs' -/
structure host.Host where
  process : rime_earned.process.Process
  limits : host.Limits
  callers : alloc.vec.Vec host.Caller
  slots : alloc.vec.Vec host.Slot
  messages : alloc.vec.Vec ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) ×
    (alloc.vec.Vec Std.U8))
  sets : alloc.vec.Vec ((Array Std.U8 64#usize) × Std.U64)
  ended : Bool

/-- [rime_earned::host::Moved]
    Source: 'rime-earned/src/host.rs' -/
@[discriminant isize]
inductive host.Moved where
| On : host.State → alloc.vec.Vec Std.U8 → host.Moved
| Stays :
  host.State →
  core.result.Result (alloc.vec.Vec Std.U8) Abort →
  host.Moved
| Ended : Abort → host.Moved

end rime_earned
