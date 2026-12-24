-- Written by code/translate.sh from the crate rime-earned. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.RimeEarned.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace rime_earned

variable [X : Ext]

/-- [rime_earned::fixed_set::recover::Piece]
    Source: 'rime-earned/src/fixed_set/recover.rs' -/
structure fixed_set.recover.Piece where
  key : capped.wipe.Wiped (Array Std.U8 32#usize)
  x : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  short : capped.wipe.Wiped (Array Std.U8 32#usize)
  «seal» : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::signer::Formed]
    Source: 'rime-earned/src/signer.rs' -/
structure signer.Formed where
  rest : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I64 256#usize))
  answer : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))

/-- [rime_earned::groups::class::Class]
    Source: 'rime-earned/src/groups/class.rs' -/
structure groups.class.Class where
  row : params.Row
  alpha : Array Std.U64 9#usize
  weights : Array (Array (Array Std.I64 3#usize) 9#usize) 2#usize

/-- [rime_earned::groups::draw::Input]
    Source: 'rime-earned/src/groups/draw.rs' -/
@[reducible]
def _root_.rime_earned.groups.draw.Input := mldsa.keccak.Xof

/-- [rime_earned::groups::copies::Seeds]
    Source: 'rime-earned/src/groups/copies.rs' -/
structure groups.copies.Seeds where
  own : capped.wipe.Wiped (Array Std.U8 32#usize)
  shared : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))

/-- [rime_earned::groups::copies::Source]
    Source: 'rime-earned/src/groups/copies.rs' -/
structure groups.copies.Source where
  «class» : groups.class.Class
  sid : Array Std.U8 64#usize
  salt : Array Std.U8 64#usize
  shapes : alloc.vec.Vec gauss.Shape

/-- [rime_earned::groups::draw::Draw]
    Source: 'rime-earned/src/groups/draw.rs' -/
@[reducible]
def _root_.rime_earned.groups.draw.Draw := mldsa.keccak.Stream

/-- [rime_earned::groups::store::Body]
    Source: 'rime-earned/src/groups/store.rs' -/
structure groups.store.Body where
  pairs : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U8 32#usize))
  seeds : groups.copies.Seeds
  share : capped.wipe.Wiped (alloc.vec.Vec (Array Std.U32 256#usize))
  drawn : capped.wipe.Wiped (Array Std.U8 64#usize)

/-- [rime_earned::groups::store::Store]
    Source: 'rime-earned/src/groups/store.rs' -/
structure groups.store.Store where
  gid : Array Std.U8 64#usize
  i : Std.Usize
  «name» : Array Std.U8 64#usize
  tag : capped.wipe.Wiped (Array Std.U8 32#usize)
  source : groups.copies.Source
  body : groups.store.Body
  own : capped.wipe.Wiped (Array Std.U8 32#usize)
  «seal» : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::pieces::shares::Shares]
    Source: 'rime-earned/src/pieces/shares.rs' -/
structure pieces.shares.Shares where
  i : Std.U16
  salt : Array Std.U8 64#usize
  sets : alloc.vec.Vec Std.U64
  places : alloc.vec.Vec Std.Usize
  seeds : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  held : Std.Usize
  shapes : alloc.vec.Vec gauss.Shape
  kept : capped.wipe.Wiped (alloc.vec.Vec (Array Std.I32 256#usize))
  own : capped.wipe.Wiped (Array Std.U8 32#usize)
  pairs : capped.wipe.Wiped (alloc.vec.Vec Std.U8)
  «seal» : capped.wipe.Wiped (Array Std.U8 32#usize)
  short : capped.wipe.Wiped (Array Std.U8 32#usize)

/-- [rime_earned::signer::Secret]
    Source: 'rime-earned/src/signer.rs' -/
@[discriminant isize]
inductive signer.Secret where
| Fixed : fixed_set.recover.Piece → signer.Secret
| Pieces : pieces.shares.Shares → signer.Secret
| Groups : groups.store.Store → signer.Secret

/-- [rime_earned::signer::Signer]
    Source: 'rime-earned/src/signer.rs' -/
structure signer.Signer where
  g : group.Group
  i : Std.U16
  secret : signer.Secret

end rime_earned
