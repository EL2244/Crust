-- Written by code/translate.sh from the crate all-live. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace all_live

/-- [all_live::accept::Wide]
    Source: 'all-live/src/accept.rs' -/
structure accept.Wide where
  low : Std.U128
  high : Std.U128

/-- [all_live::piece::Pair]
    Source: 'all-live/src/piece.rs' -/
structure piece.Pair where
  one : alloc.vec.Vec (Array Std.I32 256#usize)
  two : alloc.vec.Vec (Array Std.I32 256#usize)

/-- [all_live::params::Pieces]
    Source: 'all-live/src/params.rs' -/
inductive params.Pieces where
| Narrow : params.Pieces
| Stock : params.Pieces
def _root_.all_live.params.Pieces.read_discriminant (x : params.Pieces) : Std.Isize :=
  match x with
  | params.Pieces.Narrow .. => 0#isize
  | params.Pieces.Stock .. => 1#isize
instance params.Pieces.discriminant : Discriminant (params.Pieces) Std.Isize := ⟨params.Pieces.read_discriminant⟩

/-- [all_live::params::Row]
    Source: 'all-live/src/params.rs' -/
structure params.Row where
  kind : params.Pieces
  t : Std.U16
  n : Std.U16
  weights : Array Std.I32 5#usize
  dense : Std.I32
  variance : Std.U64
  bound : Std.U64
  bits : Std.U32
  hidden : Std.U64
  attempts : Std.Usize
  cells : Std.U64
  table : alloc.vec.Vec Std.U64

/-- [all_live::steer::Pick]
    Source: 'all-live/src/steer.rs' -/
structure steer.Pick where
  offset : Std.U32
  w1 : alloc.vec.Vec (Array Std.U32 256#usize)
  hash : Array Std.U8 48#usize
  c : Array Std.U32 256#usize

/-- [all_live::coordinator::Session]
    Source: 'all-live/src/coordinator.rs' -/
structure coordinator.Session where
  gid : Array Std.U8 64#usize
  stage : Std.U8
  digests : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8
  mu : Array Std.U8 64#usize
  seeds : alloc.vec.Vec Std.U8
  picks : alloc.vec.Vec steer.Pick
  passed : Std.U64

/-- [all_live::Abort]
    Source: 'all-live/src/lib.rs' -/
inductive Abort where
| Malformed : Abort
| Coordinator : Abort
| Party : Std.U16 → Abort
| Nobody : Abort
| Refused : Abort
def _root_.all_live.Abort.read_discriminant (x : Abort) : Std.Isize :=
  match x with
  | Abort.Malformed .. => 0#isize
  | Abort.Coordinator .. => 1#isize
  | Abort.Party .. => 2#isize
  | Abort.Nobody .. => 3#isize
  | Abort.Refused .. => 4#isize
instance Abort.discriminant : Discriminant (Abort) Std.Isize := ⟨Abort.read_discriminant⟩

/-- [all_live::steer::Table]
    Source: 'all-live/src/steer.rs' -/
structure steer.Table where
  first : alloc.vec.Vec (Array Std.U16 768#usize)
  second : alloc.vec.Vec (Array Std.U16 768#usize)
  coarse : alloc.vec.Vec (Array Std.U8 768#usize)
  low : alloc.vec.Vec (Array Std.I16 512#usize)

/-- [all_live::group::Group]
    Source: 'all-live/src/group.rs' -/
structure group.Group where
  row : params.Row
  gid : Array Std.U8 64#usize
  pk : alloc.vec.Vec Std.U8
  key : mldsa.verify.PublicKey
  digests : alloc.vec.Vec Std.U8
  steer : all_live.steer.Table
  nonce : gauss.Shape
  pad : gauss.Shape

/-- [all_live::wipe::Wiped]
    Source: 'all-live/src/wipe.rs' -/
@[reducible]
def _root_.all_live.wipe.Wiped (T : Type) := T

/-- [all_live::pack::Reader]
    Source: 'all-live/src/pack.rs' -/
structure pack.Reader where
  «at» : Std.Usize

/-- [all_live::party::Signer]
    Source: 'all-live/src/party.rs' -/
structure party.Signer where
  g : group.Group
  i : Std.U16
  piece : wipe.Wiped all_live.piece.Pair
  keys : wipe.Wiped (alloc.vec.Vec Std.U8)

/-- [all_live::party::Owner]
    Source: 'all-live/src/party.rs' -/
structure party.Owner where
  gid : Array Std.U8 64#usize
  i : Std.U16

/-- [all_live::party::Committed]
    Source: 'all-live/src/party.rs' -/
structure party.Committed where
  owner : party.Owner
  token : wipe.Wiped (Array Std.U8 64#usize)
  nonces : alloc.vec.Vec (wipe.Wiped piece.Pair)
  seed : wipe.Wiped (Array Std.U8 48#usize)
  digest : Array Std.U8 64#usize

/-- [all_live::party::Revealed]
    Source: 'all-live/src/party.rs' -/
structure party.Revealed where
  c : party.Committed
  mu : Array Std.U8 64#usize
  session : Array Std.U8 64#usize
  digests : alloc.vec.Vec Std.U8
  sum : alloc.vec.Vec Std.U8

/-- [all_live::party::Flagged]
    Source: 'all-live/src/party.rs' -/
structure party.Flagged where
  owner : party.Owner
  label : Array Std.U8 64#usize
  nonces : alloc.vec.Vec (wipe.Wiped piece.Pair)
  picks : alloc.vec.Vec (Option steer.Pick)
  bits : wipe.Wiped (alloc.vec.Vec Std.U8)

end all_live
