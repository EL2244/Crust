-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.ChainBoard.Funs
import Rust.Std.Extra.Bytes
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::streams::Message]
    Source: 'prepared/src/streams.rs' -/
@[discriminant isize]
inductive streams.Message where
| Entry : board.Entry → streams.Message
| Vouch : bytes.bytes.Bytes → streams.Message
| Want :
  (Std.U8 × (Array Std.U8 48#usize)) →
  Std.U32 →
  Std.U8 →
  Std.U8 →
  streams.Message
| Chunk :
  (Std.U8 × (Array Std.U8 48#usize)) →
  Std.U32 →
  Std.U32 →
  bytes.bytes.Bytes →
  streams.Message
| Have : Std.U64 → Std.U64 → Array Std.U8 48#usize → Std.U32 → streams.Message

/-- [chain_prepared::streams::Gathered]
    Source: 'prepared/src/streams.rs' -/
@[reducible]
def _root_.chain_prepared.streams.Gathered (S : Type) :=
  alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize)
  (alloc.collections.btree.map.BTreeMap Std.U16 S Global) Global

/-- [chain_prepared::streams::Stream]
    Source: 'prepared/src/streams.rs' -/
structure streams.Stream where
  order : Std.U64
  most : Std.Usize
  held : alloc.vec.Vec Std.U8
  ahead : alloc.collections.btree.map.BTreeMap Std.Usize (Std.Usize ×
    (alloc.vec.Vec Std.U8)) Global
  «open» : Option Std.Usize
  repeated : Option Std.Usize
  again : (Std.Usize × Std.Usize)
  asked : Std.Usize
  sent : (Std.U64 × Std.U64)
  since : Std.U64
  misses : Std.U32
  leave : Std.U64
  yields : Bool
  done : Bool

/-- [chain_prepared::streams::Lane]
    Source: 'prepared/src/streams.rs' -/
structure streams.Lane where
  streams : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) chain_prepared.streams.Stream Global
  stale : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) (Std.Usize × Std.U32 × Std.U64) Global
  heard : Std.U64
  came : Std.U64
  wait : Std.U64
  ended : Std.U64

/-- [chain_prepared::streams::Streams]
    Source: 'prepared/src/streams.rs' -/
structure streams.Streams (P : Type) where
  lanes : alloc.collections.btree.map.BTreeMap (P × Std.U8) streams.Lane Global
  served : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
    48#usize))) Std.Usize Global
  spent : alloc.collections.btree.map.BTreeMap P Std.U64 Global
  busy : alloc.collections.btree.map.BTreeMap P Std.U64 Global
  ticks : Std.U64
  window : Std.Usize

end chain_prepared
