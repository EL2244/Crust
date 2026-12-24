-- Written by code/translate.sh from the crate chain-relay. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.Cow
import Rust.Std.Extra.NonZero
import Rust.Std.Extra.NonZeroMore
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_relay

/-- [core::marker::PhantomData]
    Source: 'core/src/marker.rs' -/
@[reducible]
def _root_.chain_relay.core.marker.PhantomData (T : Type) := Unit

/-- [chain_relay::core::Settings]
    Source: 'relay/src/core.rs' -/
structure core.Settings where
  grace : core.time.Duration
  hold : core.time.Duration
  timeout : core.time.Duration
  keep : core.time.Duration
  keep_least : Std.Usize
  keep_most : Std.Usize
  share : Option (core.num.nonzero.NonZero Std.U32
    core.num.niche_types.NonZeroU32Inner)
  rate : Option (core.num.nonzero.NonZero Std.U64
    core.num.niche_types.NonZeroU64Inner)
  votes : Std.Usize
  announced : Std.Usize
  waiting : Std.Usize
  replay : Bool

/-- [chain_relay::core::Action]
    Source: 'relay/src/core.rs' -/
@[discriminant isize]
inductive core.Action where
| Broadcast : bytes.bytes.Bytes → core.Action
| Send : Std.U32 → bytes.bytes.Bytes → core.Action
| Deliver : Std.U32 → bytes.bytes.Bytes → core.Action
| Replay : Std.U32 → bytes.bytes.Bytes → core.Action

/-- [chain_relay::core::Counts]
    Source: 'relay/src/core.rs' -/
structure core.Counts where
  announced : Std.U64
  whole : Std.U64
  asked : Std.U64
  filled : Std.U64
  filled_bytes : Std.U64
  refused : Std.U64
  rebuilt : Std.U64
  pulled : Std.U64
  replayed : Std.U64
  malformed : Std.U64

/-- [chain_relay::wire::Kind]
    Source: 'relay/src/wire.rs' -/
@[discriminant isize]
inductive wire.Kind where
| Notarize : wire.Kind
| Nullify : wire.Kind
| Finalize : wire.Kind

/-- [chain_relay::wire::Slot]
    Source: 'relay/src/wire.rs' -/
structure wire.Slot where
  view : Std.U64
  kind : wire.Kind

/-- [chain_relay::core::Kept]
    Source: 'relay/src/core.rs' -/
structure core.Kept where
  slot : wire.Slot
  digest : bytes.bytes.Bytes
  message : bytes.bytes.Bytes
  parts : bytes.bytes.Bytes
  part : Std.Usize
  held : Std.Usize
  digests : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  announce : bytes.bytes.Bytes
  first : core.time.Duration
  «at» : core.time.Duration
  taken : alloc.vec.Vec Std.U32
  repeated : Bool
  heard : alloc.vec.Vec Std.U32

/-- [chain_relay::core::Waiting]
    Source: 'relay/src/core.rs' -/
structure core.Waiting where
  peer : Std.U32
  slot : wire.Slot
  digest : bytes.bytes.Bytes
  missing : alloc.vec.Vec Bool
  ready : core.time.Duration
  toss : Std.U64

/-- [chain_relay::layout::Shape]
    Source: 'relay/src/layout.rs' -/
structure layout.Shape where
  signers : alloc.vec.Vec Std.U32
  part : Std.Usize
  head : Std.Usize
  tail : Std.Usize

/-- [chain_relay::core::Offer]
    Source: 'relay/src/core.rs' -/
structure core.Offer where
  peer : Std.U32
  subject : bytes.bytes.Bytes
  frame : bytes.bytes.Bytes
  digest : bytes.bytes.Bytes
  shape : layout.Shape
  fresh : Bool
  «open» : Option core.time.Duration
  running : Bool
  answer : Option (alloc.vec.Vec Std.U8)

/-- [chain_relay::core::Want]
    Source: 'relay/src/core.rs' -/
structure core.Want where
  slot : wire.Slot
  offers : alloc.vec.Vec core.Offer
  due : Option core.time.Duration
  reach : Std.Usize
  asked : alloc.vec.Vec Std.U32
  began : core.time.Duration
  parked : Option Std.Usize
  given : alloc.vec.Vec (Std.U32 × core.time.Duration)
  gave : alloc.vec.Vec Std.U32

/-- [chain_relay::core::{chain_relay::core::Want}::hear::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.hear.closure := Std.U32

/-- [chain_relay::core::{chain_relay::core::Want}::blocked::{closure#1}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.blocked.closure_1 := Std.U32

/-- [chain_relay::core::{chain_relay::core::Want}::blocked::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.blocked.closure := Std.U32

/-- [chain_relay::core::{chain_relay::core::Want}::rest::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Want.rest.closure := Unit

/-- [chain_relay::core::Vote]
    Source: 'relay/src/core.rs' -/
structure core.Vote where
  slot : wire.Slot
  message : bytes.bytes.Bytes
  subject : bytes.bytes.Bytes
  part : bytes.bytes.Bytes
  digest : Option (alloc.vec.Vec Std.U8)
  early : Bool
  pinned : core.time.Duration

/-- [chain_relay::core::PeerState]
    Source: 'relay/src/core.rs' -/
structure core.PeerState where
  blocked : Bool
  votes : alloc.vec.Vec core.Vote
  announced : alloc.vec.Vec wire.Slot
  failed : Std.U64
  since : Std.Usize
  asked : Std.U64
  turned : (Std.U64 × Std.U64)
  heard : core.time.Duration
  cycle : Std.U64
  credit : Std.U64
  mark : Std.U64

/-- [chain_relay::core::{chain_relay::core::PeerState}::forget::{closure#1}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.forget.closure_1 := wire.Slot

/-- [chain_relay::core::{chain_relay::core::PeerState}::forget::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.forget.closure := wire.Slot

/-- [chain_relay::core::{chain_relay::core::PeerState}::voted::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.voted.closure := Slice Std.U8

/-- [chain_relay::core::{chain_relay::core::PeerState}::early::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.PeerState.early.closure := Std.U64

/-- [chain_relay::core::Rank]
    Source: 'relay/src/core.rs' -/
structure core.Rank where
  keys : alloc.vec.Vec Std.U64
  offer : Std.Usize

/-- [chain_relay::core::Survey]
    Source: 'relay/src/core.rs' -/
structure core.Survey where
  order : alloc.vec.Vec core.Rank
  rebuilt : Option (Std.Usize × bytes.bytes.Bytes)
  again : alloc.vec.Vec (Std.Usize × bytes.bytes.Bytes)

/-- [chain_relay::core::Turn]
    Source: 'relay/src/core.rs' -/
structure core.Turn where
  fresh : Bool
  met : alloc.vec.Vec (Std.U32 × wire.Slot)
  first : Option (Std.U64 × Std.Usize × Std.Usize)

/-- [chain_relay::core::noted::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.noted.closure := Std.U32

/-- [chain_relay::core::Relay]
    Source: 'relay/src/core.rs' -/
structure core.Relay (L : Type) (H : Type) where
  settings : core.Settings
  layout : L
  epoch : Std.U64
  n : Std.Usize
  me : Option Std.U32
  payload : Std.Usize
  seed : Array Std.U8 32#usize
  finalized : Option Std.U64
  held : alloc.vec.Vec wire.Slot
  reached : Std.U64
  owed : Std.U64
  replay : Option core.time.Duration
  kept : alloc.vec.Vec core.Kept
  waiting : alloc.vec.Vec core.Waiting
  earned : Std.U64
  free_at : core.time.Duration
  cycle : Std.U64
  outer : Std.U64
  wants : alloc.vec.Vec core.Want
  peers : alloc.vec.Vec core.PeerState
  step : Std.U64
  turn : Option core.time.Duration
  goals : ((alloc.vec.Vec (Std.U32 × wire.Slot)) × (alloc.vec.Vec (Std.U32 ×
    wire.Slot)))
  actions : alloc.vec.Vec core.Action
  counts : core.Counts
  hasher : core.marker.PhantomData H

/-- [chain_relay::core::add_slot::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.add_slot.closure := wire.Slot

/-- [chain_relay::core::ones::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.ones.closure := Unit

/-- Trait declaration: [chain_relay::ext::Hash]
    Source: 'relay/src/ext.rs' -/
structure ext.Hash (Self : Type) where
  SIZE : Result Std.Usize
  of : Slice (Slice Std.U8) → Result (alloc.vec.Vec Std.U8)

/-- Trait declaration: [chain_relay::layout::Layout]
    Source: 'relay/src/layout.rs' -/
structure layout.Layout (Self : Type) where
  corecloneCloneInst : core.clone.Clone Self
  arrange : Self → Std.Usize → Slice Std.U8 → Result (Option (alloc.borrow.Cow
    (Slice Std.U8) (alloc.vec.Vec Std.U8)))
  restore : Self → Std.Usize → Slice Std.U8 → Result (Option (alloc.borrow.Cow
    (Slice Std.U8) (alloc.vec.Vec Std.U8)))
  frame : Self → Std.Usize → Slice Std.U8 → Result (Option (alloc.vec.Vec
    Std.U8))
  shape : Self → Std.Usize → Slice Std.U8 → Result (Option layout.Shape)
  part : Self → Slice Std.U8 → Result (Option (Slice Std.U8))

/-- [chain_relay::wire::read_varint::{closure}]
    Source: 'relay/src/wire.rs' -/
@[reducible]
def _root_.chain_relay.wire.read_varint.closure := Unit

/-- [chain_relay::wire::Subject]
    Source: 'relay/src/wire.rs' -/
structure wire.Subject where
  epoch : Std.U64
  slot : wire.Slot
  len : Std.Usize

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::reach::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.reach.closure (L : Type) (H : Type) := Std.U64

/-- [chain_relay::wire::Message]
    Source: 'relay/src/wire.rs' -/
@[discriminant isize]
inductive wire.Message where
| Announce :
  bytes.bytes.Bytes →
  bytes.bytes.Bytes →
  bytes.bytes.Bytes →
  wire.Message
| Ask :
  bytes.bytes.Bytes →
  bytes.bytes.Bytes →
  bytes.bytes.Bytes →
  wire.Message
| Fill : bytes.bytes.Bytes → bytes.bytes.Bytes → wire.Message
| Refuse : bytes.bytes.Bytes → wire.Message

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{closure#1}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.recall.closure_1 (L : Type) (H : Type) :=
  wire.Slot × bytes.bytes.Bytes

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::recall::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.recall.closure (L : Type) (H : Type) := wire.Slot

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{closure#1}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.mark_held.closure_1 (L : Type) (H : Type) := wire.Slot

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::mark_held::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.mark_held.closure (L : Type) (H : Type) := Std.U64

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{closure#1}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.thank.closure_1 (L : Type) (H : Type) :=
  Option (alloc.vec.Vec Std.U8)

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::thank::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.thank.closure (L : Type) (H : Type) := Unit

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::remember::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.remember.closure (L : Type) (H : Type) := core.time.Duration

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::unplayed::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.unplayed.closure (L : Type) (H : Type) := bytes.bytes.Bytes

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::failed::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.failed.closure (L : Type) (H : Type) := core.time.Duration

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::open_in::{closure}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.open_in.closure (L : Type) (H : Type) := Std.U32 × Slice Std.U8

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::drained::{closure}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.drained.closure (L : Type) (H : Type) :=
  core.time.Duration × Std.Usize

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{closure#2}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.asked.closure_2 (L : Type) (H : Type) := Std.U32

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{closure#1}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.asked.closure_1 (L : Type) (H : Type) :=
  Std.U32 × bytes.bytes.Bytes

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::asked::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.asked.closure (L : Type) (H : Type) := bytes.bytes.Bytes

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{closure#1}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.withdraw.closure_1 (L : Type) (H : Type) := Std.U32

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::withdraw::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.withdraw.closure (L : Type) (H : Type) := wire.Slot

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{closure#1}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.awaited.closure_1 (L : Type) (H : Type) := Std.U32

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::awaited::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.awaited.closure (L : Type) (H : Type) := Std.U32

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{closure#1}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.announced.closure_1 (L : Type) (H : Type) := wire.Slot

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::announced::{closure}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.announced.closure (L : Type) (H : Type) := Std.U32 × wire.Slot

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::answer::{closure}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.answer.closure (L : Type) (H : Type) :=
  bytes.bytes.Bytes × alloc.vec.Vec Bool

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{closure#1}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.can_pin.closure_1 (L : Type) (H : Type) :=
  Slice Std.U8 × Bool × core.time.Duration

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::can_pin::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.can_pin.closure (L : Type) (H : Type) := core.time.Duration

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{closure#1}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.block.closure_1 (L : Type) (H : Type) := Std.U32

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::block::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.block.closure (L : Type) (H : Type) := core.time.Duration

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::look::{closure}]
    Source: 'relay/src/core.rs' -/
@[reducible]
def _root_.chain_relay.core.Relay.look.closure (L : Type) (H : Type) := alloc.vec.Vec Std.U64

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::lacking::{closure}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.lacking.closure (L : Type) (H : Type) :=
  core.Relay L H × core.time.Duration × core.Offer

/-- [chain_relay::core::{chain_relay::core::Relay<L, H>}::real::{closure}]
    Source: 'relay/src/core.rs' -/
def _root_.chain_relay.core.Relay.real.closure (L : Type) (H : Type) :=
  core.time.Duration × core.time.Duration

/-- [chain_relay::layout::Lists]
    Source: 'relay/src/layout.rs' -/
structure layout.Lists where
  before : Std.Usize
  width : Std.Usize
  after : Std.Usize
  part : Std.Usize
  offset : Std.Usize

/-- [chain_relay::layout::Whole]
    Source: 'relay/src/layout.rs' -/
structure layout.Whole where
  max : Std.Usize

end chain_relay
