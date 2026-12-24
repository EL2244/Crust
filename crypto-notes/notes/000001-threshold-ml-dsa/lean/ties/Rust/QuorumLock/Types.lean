-- Written by code/translate.sh from the crate quorum-lock. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace quorum_lock

/-- [quorum_lock::Abort]
    Source: 'quorum-lock/src/lib.rs' -/
inductive Abort where
| Params : Abort
| Malformed : Abort
| Closed : Abort
def _root_.quorum_lock.Abort.read_discriminant (x : Abort) : Std.Isize :=
  match x with
  | Abort.Params .. => 0#isize
  | Abort.Malformed .. => 1#isize
  | Abort.Closed .. => 2#isize
instance Abort.discriminant : Discriminant (Abort) Std.Isize := ⟨Abort.read_discriminant⟩

/-- [quorum_lock::Params]
    Source: 'quorum-lock/src/lib.rs' -/
structure Params where
  n : Std.Usize
  f : Std.Usize
  terms : Std.Usize
  tag : Std.Usize
  payload : Std.Usize

/-- [quorum_lock::open::Opened]
    Source: 'quorum-lock/src/open.rs' -/
structure open.Opened where
  keys : alloc.vec.Vec (Array Std.U32 9#usize)
  payloads : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))
  tests : Std.Usize

/-- [quorum_lock::vote::Vote]
    Source: 'quorum-lock/src/vote.rs' -/
structure vote.Vote where
  salt : Array Std.U8 16#usize
  check : Array Std.U8 24#usize
  row : alloc.vec.Vec (Array Std.U32 9#usize)
  tags : alloc.vec.Vec Std.U8
  ciphertext : alloc.vec.Vec Std.U8

/-- [quorum_lock::share::Share]
    Source: 'quorum-lock/src/share.rs' -/
structure share.Share where
  params : Params
  «instance» : Array Std.U8 32#usize
  index : Std.Usize
  rows : alloc.vec.Vec (Array Std.U32 9#usize)
  columns : alloc.vec.Vec (Array Std.U32 9#usize)

end quorum_lock
