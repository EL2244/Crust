-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.RimeEarned.Funs
import Rust.RimeEarnedHeld.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::coordinator::Coordinator]
    Source: 'rime-earned/src/coordinator.rs' -/
structure coordinator.Coordinator where
  g : group.Group
  file : rime_earned.file.File
  steering : steer.Steering

/-- [rime_earned::coordinator::Stage]
    Source: 'rime-earned/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Stage where
| Commit : coordinator.Stage
| Open : coordinator.Stage
| Refine : coordinator.Stage
| Ready : coordinator.Stage
| Reveal : coordinator.Stage
| Sign : coordinator.Stage
| Ask : coordinator.Stage
| Respond : coordinator.Stage
| Waiting : coordinator.Stage
| Again : coordinator.Stage

/-- [rime_earned::coordinator::Attempt]
    Source: 'rime-earned/src/coordinator.rs' -/
structure coordinator.Attempt where
  index : Std.U16
  offset : file.Offset
  places : params.Places
  sum : alloc.vec.Vec Std.U16
  pick : Option rime_earned.pick.Pick
  _fill : Array Std.U8 6#usize

/-- [rime_earned::coordinator::Session]
    Source: 'rime-earned/src/coordinator.rs' -/
structure coordinator.Session where
  fd : Array Std.U8 64#usize
  stage : coordinator.Stage
  set : Std.U64
  signers : alloc.vec.Vec Std.U16
  seed : capped.wipe.Wiped (Array Std.U8 32#usize)
  rounds : Std.U16
  echoes : alloc.vec.Vec (Array Std.U8 16#usize)
  commits : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  list : alloc.vec.Vec Std.U8
  vw : Array Std.U8 64#usize
  sums : alloc.vec.Vec Std.U16
  low_seeds : alloc.vec.Vec Std.U8
  high_seeds : alloc.vec.Vec Std.U8
  attempts : alloc.vec.Vec (Option coordinator.Attempt)
  ctx : alloc.vec.Vec Std.U8
  msg : alloc.vec.Vec Std.U8
  asked : Std.Usize
  asks : Std.Usize
  last : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  waits : alloc.vec.Vec (Array Std.U8 16#usize)
  given : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [rime_earned::coordinator::Answer]
    Source: 'rime-earned/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Answer where
| Signed : alloc.vec.Vec Std.U8 → coordinator.Answer
| Failed : coordinator.Answer
| Waiting : alloc.vec.Vec Std.Usize → coordinator.Answer

/-- [rime_earned::process::Held]
    Source: 'rime-earned/src/process.rs' -/
structure process.Held where
  s : signer.Signer
  date : Std.U64
  credits : alloc.vec.Vec Std.U64
  sets : alloc.vec.Vec Std.U64
  rests : alloc.vec.Vec signer.Formed
  checks : capped.wipe.Wiped (Array Std.U64 64#usize)
  next : Std.Usize

/-- [rime_earned::process::Process]
    Source: 'rime-earned/src/process.rs' -/
structure process.Process where
  names : Array Std.U8 64#usize
  made : Std.U64
  accounts : alloc.vec.Vec (Array Std.U8 32#usize)
  keys : alloc.vec.Vec process.Held

/-- [rime_earned::session::Ready]
    Source: 'rime-earned/src/session.rs' -/
structure session.Ready where
  y : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  c : Array Std.U32 256#usize
  ctilde : alloc.vec.Vec Std.U8

/-- [rime_earned::session::Stop]
    Source: 'rime-earned/src/session.rs' -/
@[discriminant isize]
inductive session.Stop (S : Type) where
| Stranger : S → session.Stop S
| Wait : S → alloc.vec.Vec Std.U8 → session.Stop S
| Ended : Abort → session.Stop S

/-- [rime_earned::session::Name]
    Source: 'rime-earned/src/session.rs' -/
structure session.Name where
  home : Array Std.U8 74#usize
  gid : Array Std.U8 64#usize
  account : Array Std.U8 32#usize
  cm : Array Std.U8 64#usize

/-- [rime_earned::session::Drawn]
    Source: 'rime-earned/src/session.rs' -/
structure session.Drawn where
  «name» : session.Name
  second : Array Std.U8 64#usize
  tk : capped.wipe.Wiped (Array Std.U8 64#usize)
  seeds : capped.wipe.Wiped (Array Std.U8 96#usize)
  fine : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  nonces : alloc.vec.Vec nonce.Nonce

/-- [rime_earned::session::Kept]
    Source: 'rime-earned/src/session.rs' -/
structure session.Kept where
  o : alloc.vec.Vec Std.U32
  places : params.Places
  sum : alloc.vec.Vec Std.U16

/-- [rime_earned::session::Committed]
    Source: 'rime-earned/src/session.rs' -/
@[reducible]
def _root_.rime_earned.session.Committed := session.Drawn

/-- [rime_earned::session::Opened]
    Source: 'rime-earned/src/session.rs' -/
structure session.Opened where
  d : session.Drawn
  set : Std.U64
  mirror : Std.U64
  formed : signer.Formed
  fd : Array Std.U8 64#usize
  list : alloc.vec.Vec Std.U8
  sums : alloc.vec.Vec Std.U16
  vw : Array Std.U8 64#usize

/-- [rime_earned::session::Refined]
    Source: 'rime-earned/src/session.rs' -/
structure session.Refined where
  d : session.Drawn
  set : Std.U64
  mirror : Std.U64
  formed : signer.Formed
  list : alloc.vec.Vec Std.U8
  base : alloc.vec.Vec Std.U16
  kept : alloc.vec.Vec (Option session.Kept)
  vw : Array Std.U8 64#usize

/-- [rime_earned::session::Revealed]
    Source: 'rime-earned/src/session.rs' -/
structure session.Revealed where
  r : session.Refined
  mu : Array Std.U8 64#usize

/-- [rime_earned::session::Flagged]
    Source: 'rime-earned/src/session.rs' -/
structure session.Flagged where
  «name» : session.Name
  set : Std.U64
  mirror : Std.U64
  answer : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  vw : Array Std.U8 64#usize
  ready : alloc.vec.Vec (Option session.Ready)
  given : Std.Usize

end rime_earned
