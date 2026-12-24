-- Written by code/translate.sh from the crate chain-prepared. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.ChainBoard.Funs
import Rust.ChainStreams.Funs
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.VecDeque
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_prepared

variable [X : chain_prepared.Ext]

/-- [chain_prepared::desk::gate::Verdict]
    Source: 'prepared/src/desk/gate.rs' -/
@[discriminant isize]
inductive desk.gate.Verdict where
| Refused : desk.gate.Verdict
| Pooled : desk.gate.Verdict
| Tested : desk.gate.Verdict

/-- [chain_prepared::desk::gate::Gate]
    Source: 'prepared/src/desk/gate.rs' -/
structure desk.gate.Gate (P : Type) where
  vouches : alloc.collections.btree.map.BTreeMap (Std.U8 × Std.U16)
    bytes.bytes.Bytes Global
  tried : alloc.collections.btree.map.BTreeMap (P × Std.U8) Std.U64 Global

/-- [chain_prepared::service::Coming]
    Source: 'prepared/src/service.rs' -/
structure service.Coming (P : Type) where
  setup : alloc.sync.Arc varve.setup.Setup
  roots : board.Roots
  names : alloc.sync.Arc (alloc.vec.Vec P)

/-- [chain_prepared::desk::Chain]
    Source: 'prepared/src/desk/mod.rs' -/
structure desk.Chain (P : Type) where
  height : Std.U64
  session : Option board.Session
  names : alloc.sync.Arc (alloc.vec.Vec P)
  voters : alloc.sync.Arc (alloc.vec.Vec P)
  named : alloc.collections.btree.map.BTreeMap Std.U64 (service.Coming P)
    Global

/-- [chain_prepared::desk::heard::Seen]
    Source: 'prepared/src/desk/heard.rs' -/
structure desk.heard.Seen where
  voters : alloc.collections.btree.map.BTreeMap Std.U16 Std.U32 Global
  lacks : Option Bool
  asked : Bool

/-- [chain_prepared::desk::heard::Heard]
    Source: 'prepared/src/desk/heard.rs' -/
structure desk.heard.Heard (P : Type) where
  seen : alloc.collections.btree.map.BTreeMap (Std.U64 × (Std.U64 × (Array
    Std.U8 48#usize))) desk.heard.Seen Global
  told : alloc.collections.btree.map.BTreeMap Std.U16 Std.U64 Global
  early : alloc.collections.btree.map.BTreeMap P (alloc.vec.Vec ((Std.U64 ×
    (Std.U64 × (Array Std.U8 48#usize))) × Std.U32)) Global
  length : Std.U64
  largest : Std.Usize

/-- [chain_prepared::desk::needs::Needs]
    Source: 'prepared/src/desk/needs.rs' -/
structure desk.needs.Needs (P : Type) (F : Type) where
  me : P
  fragment : F
  wanted : alloc.collections.btree.map.BTreeMap (P × (Std.U8 × (Array Std.U8
    48#usize))) (Std.U64 × Std.Usize) Global

/-- [chain_prepared::desk::shelf::Piece]
    Source: 'prepared/src/desk/shelf.rs' -/
structure desk.shelf.Piece where
  data : bytes.bytes.Bytes
  «at» : Std.U64
  fragment : Option bytes.bytes.Bytes

/-- [chain_prepared::desk::shelf::Shelf]
    Source: 'prepared/src/desk/shelf.rs' -/
structure desk.shelf.Shelf (P : Type) where
  pieces : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) desk.shelf.Piece Global
  «open» : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) (Std.U128 × Std.U16) Global
  voted : alloc.collections.vec_deque.VecDeque ((Array Std.U8 48#usize) ×
    (alloc.sync.Arc (alloc.vec.Vec P))) Global
  bundles : alloc.collections.btree.map.BTreeMap (Std.U16 × (Std.U16 × (Array
    Std.U8 48#usize))) (Option Bool) Global
  turn : Std.U64
  streams : chain_prepared.streams.Streams P

/-- [chain_prepared::desk::room::Code]
    Source: 'prepared/src/desk/room.rs' -/
structure desk.room.Code (P : Type) where
  peer : P
  piece : (Std.U8 × (Array Std.U8 48#usize))
  n : Std.Usize
  k : Std.U16
  data : bytes.bytes.Bytes
  turn : Std.U64

/-- [chain_prepared::desk::room::Out]
    Source: 'prepared/src/desk/room.rs' -/
structure desk.room.Out (P : Type) where
  sends : alloc.vec.Vec (P × streams.Message)
  jobs : alloc.vec.Vec (desk.room.Code P)

/-- [chain_prepared::desk::room::Room]
    Source: 'prepared/src/desk/room.rs' -/
structure desk.room.Room (P : Type) where
  me : P
  parked : alloc.collections.btree.map.BTreeMap P
    (alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
    ((Std.U32 × Std.U8 × Std.U8) × Std.U64) Global) Global
  coding : alloc.collections.btree.map.BTreeMap (P × Std.U8) (Std.U8 × (Array
    Std.U8 48#usize)) Global
  turn : Std.U64

/-- [chain_prepared::desk::shelf::Unbundle]
    Source: 'prepared/src/desk/shelf.rs' -/
structure desk.shelf.Unbundle where
  key : (Std.U16 × (Std.U16 × (Array Std.U8 48#usize)))
  turn : Std.U64
  bundle : bytes.bytes.Bytes
  signed : bytes.bytes.Bytes
  owed : Std.U128
  most : Std.Usize
  size : Std.U32

/-- [chain_prepared::desk::shelf::Reply]
    Source: 'prepared/src/desk/shelf.rs' -/
@[discriminant isize]
inductive desk.shelf.Reply where
| Nothing : desk.shelf.Reply
| Receipt : board.Entry → Bool → desk.shelf.Reply
| Show : board.Post → alloc.vec.Vec bytes.bytes.Bytes → desk.shelf.Reply

/-- [chain_prepared::desk::shelf::Delivery]
    Source: 'prepared/src/desk/shelf.rs' -/
@[discriminant isize]
inductive desk.shelf.Delivery where
| Waits : desk.shelf.Delivery
| Lapsed : desk.shelf.Delivery
| Due :
  alloc.vec.Vec (Std.U16 × bytes.bytes.Bytes × bytes.bytes.Bytes) →
  desk.shelf.Delivery

/-- [chain_prepared::desk::shelf::{chain_prepared::desk::shelf::Shelf<P>}::forget::{closure}]
    Source: 'prepared/src/desk/shelf.rs' -/
@[reducible]
def _root_.chain_prepared.desk.shelf.Shelf.forget.closure (P : Type) :=
  alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8 48#usize))
  desk.shelf.Piece Global

/-- [chain_prepared::desk::slots::Shard]
    Source: 'prepared/src/desk/slots.rs' -/
structure desk.slots.Shard (P : Type) (S : Type) where
  peer : P
  «name» : (Std.U8 × (Array Std.U8 48#usize))
  shards : S
  slot : Std.U64
  n : Std.Usize
  k : Std.U16
  bytes : alloc.vec.Vec Std.U8

/-- [chain_prepared::desk::slots::Slots]
    Source: 'prepared/src/desk/slots.rs' -/
structure desk.slots.Slots (P : Type) (S : Type) where
  shards : alloc.collections.btree.map.BTreeMap (Std.U8 × (Array Std.U8
    48#usize)) (Std.U64 × (Option S)) Global
  made : Std.U64
  arrived : alloc.vec.Vec (P × (Std.U8 × (Array Std.U8 48#usize)) ×
    (alloc.vec.Vec Std.U8))

end chain_prepared
