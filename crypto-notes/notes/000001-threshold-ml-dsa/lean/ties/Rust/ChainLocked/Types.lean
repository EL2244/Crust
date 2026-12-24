-- Written by code/translate.sh from the crate chain-locked. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Chain.Funs
import Rust.Freshet.Funs
import Rust.FreshetStored.Funs
import Rust.ChainLocked.Models
import Rust.Std.Extra.BTreeSet
import Rust.Std.Extra.Bytes
import Rust.Std.Extra.VecDeque
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_locked

/-- [chain_relay::layout::Shape]
    Source: 'relay/src/layout.rs' -/
structure chain_relay.layout.Shape where
  signers : alloc.vec.Vec Std.U32
  part : Std.Usize
  head : Std.Usize
  tail : Std.Usize

/-- [chain_scheme::keys::Signature]
    Source: 'scheme/src/keys.rs' -/
@[reducible]
def _root_.chain_locked.chain_scheme.keys.Signature := bytes.bytes.Bytes

/-- [chain_scheme::list::List]
    Source: 'scheme/src/list.rs' -/
@[reducible]
def _root_.chain_locked.chain_scheme.list.List := bytes.bytes.Bytes

/-- [chain_locked::client::Keys]
    Source: 'locked/src/client.rs' -/
structure client.Keys where
  domain : Array Std.U8 48#usize
  epoch : Std.U64
  carded : freshet.card.Carded

/-- Trait declaration: [chain_locked::ext::Keys]
    Source: 'locked/src/ext.rs' -/
structure ext.Keys (Self : Type) where
  verify : Self → Std.Usize → Slice Std.U8 → Slice Std.U8 → Result Bool
  sign : Self → Slice Std.U8 → Result (Option chain_scheme.keys.Signature)
  list : Self → Slice (Option chain_scheme.keys.Signature) → Result (Option
    chain_scheme.list.List)

/-- Trait declaration: [chain_locked::ext::Checks]
    Source: 'locked/src/ext.rs' -/
structure ext.Checks (Self : Type) where
  quorum : Self → Slice Std.U8 → chain_scheme.list.List → Result Bool
  count : Self → Slice Std.U8 → Std.Usize → Slice Std.U8 → Result Bool
  each : Self → Slice Std.Usize → Slice (alloc.vec.Vec Std.U8) →
    chain_scheme.list.List → Result Bool

/-- [chain_locked::notes::Known]
    Source: 'locked/src/notes.rs' -/
structure notes.Known where
  message : alloc.vec.Vec Std.U8
  head : alloc.vec.Vec Std.U8
  opened : freshet.notarization.Opened

/-- Trait declaration: [chain_locked::ext::Host]
    Source: 'locked/src/ext.rs' -/
structure ext.Host (Self : Type) where
  put : Self → Slice Std.U8 → Result Self
  fault : Self → Result Self
  opened : Self → Std.U64 → Result ((Option notes.Known) × Self)
  «open» : Self → Std.U64 → notes.Known → Result Self
  settle : Self → Std.U64 → Result Self

/-- [chain_locked::forms::Vote]
    Source: 'locked/src/forms.rs' -/
@[reducible]
def _root_.chain_locked.forms.Vote := bytes.bytes.Bytes

/-- [chain_locked::forms::Certificate]
    Source: 'locked/src/forms.rs' -/
@[discriminant isize]
inductive forms.Certificate where
| List : chain_scheme.list.List → forms.Certificate
| Salted : chain_scheme.list.List → bytes.bytes.Bytes → forms.Certificate
| Signed : bytes.bytes.Bytes → forms.Certificate

/-- [chain_locked::held::Held]
    Source: 'locked/src/held.rs' -/
@[discriminant isize]
inductive held.Held where
| Plain : chain_scheme.keys.Signature → held.Held
| Row : chain_scheme.keys.Signature → alloc.vec.Vec Std.U8 → held.Held
| Share : alloc.vec.Vec Std.U8 → held.Held

/-- [chain_locked::held::Kind]
    Source: 'locked/src/held.rs' -/
structure held.Kind where
  plain : alloc.vec.Vec (Option chain_scheme.keys.Signature)
  done : Option forms.Certificate
  unseen : Option (alloc.vec.Vec Std.U8)

/-- [chain_locked::held::Gather]
    Source: 'locked/src/held.rs' -/
structure held.Gather where
  message : alloc.vec.Vec Std.U8
  rows : freshet.notarization.Rows
  signed : alloc.vec.Vec (Option chain_scheme.keys.Signature)
  shares : freshet.finalization.Shares
  kinds : alloc.vec.Vec held.Kind

/-- [chain_locked::session::Session]
    Source: 'locked/src/session.rs' -/
structure session.Session where
  setting : freshet.setting.Setting
  carded : freshet.card.Carded
  table : Option (alloc.sync.Arc freshet.table.Table)
  holding : Option (lock_api.mutex.Mutex parking_lot.raw_mutex.RawMutex
    freshet.holding.Holding)

/-- [chain_locked::held::State]
    Source: 'locked/src/held.rs' -/
structure held.State where
  gathers : alloc.collections.btree.map.BTreeMap Std.U64 (alloc.vec.Vec
    held.Gather) Global
  strikes : alloc.vec.Vec Std.U32

/-- [chain_locked::held::Scope]
    Source: 'locked/src/held.rs' -/
structure held.Scope where
  session : alloc.sync.Arc chain_locked.session.Session
  domain : Array Std.U8 48#usize
  epoch : Std.U64
  coins : zeroize.Zeroizing (Array Std.U8 32#usize)
  forms : Bool

/-- [chain_locked::notes::Ended]
    Source: 'locked/src/notes.rs' -/
structure notes.Ended where
  «at» : core.time.Duration
  skipped : Bool
  done : Bool

/-- [chain_locked::notes::Notes]
    Source: 'locked/src/notes.rs' -/
structure notes.Notes where
  opened : alloc.collections.btree.map.BTreeMap Std.U64 notes.Known Global
  ended : alloc.collections.btree.map.BTreeMap Std.U64 notes.Ended Global

/-- [chain_locked::prepare::rules::Plan]
    Source: 'locked/src/prepare/rules.rs' -/
structure prepare.rules.Plan where
  me : Std.Usize
  term : Array Std.U8 8#usize
  epoch : Std.U64
  group : alloc.sync.Arc freshet.prepare.shape.Group
  shape : alloc.sync.Arc freshet.prepare.shape.Shape
  began : Std.U64
  tried : Std.Usize
  carded : alloc.collections.btree.set.BTreeSet Std.Usize Global
  recorded : Option (Array Std.U8 64#usize)

/-- [chain_locked::prepare::wire::Head]
    Source: 'locked/src/prepare/wire.rs' -/
structure prepare.wire.Head where
  term : Array Std.U8 8#usize
  epoch : Std.U64
  attempt : Std.U8
  kind : Std.U8
  about : Std.U8

/-- [chain_locked::prepare::rules::Gate]
    Source: 'locked/src/prepare/rules.rs' -/
structure prepare.rules.Gate where
  head : prepare.wire.Head
  coordinator : Std.Usize
  seen : alloc.collections.btree.set.BTreeSet Std.U64 Global
  asked : alloc.collections.btree.set.BTreeSet Std.U64 Global

/-- [chain_locked::prepare::rules::Route]
    Source: 'locked/src/prepare/rules.rs' -/
@[discriminant isize]
inductive prepare.rules.Route where
| Drop : prepare.rules.Route
| Early : prepare.rules.Route
| Call : prepare.rules.Route
| Begin : prepare.rules.Route
| Take : prepare.rules.Route

/-- [chain_locked::prepare::rules::Calls]
    Source: 'locked/src/prepare/rules.rs' -/
structure prepare.rules.Calls where
  tab : Array Std.U8 64#usize
  calls : alloc.collections.btree.map.BTreeMap Std.Usize
    chain_scheme.keys.Signature Global

/-- [chain_locked::prepare::rules::Erasure]
    Source: 'locked/src/prepare/rules.rs' -/
@[discriminant isize]
inductive prepare.rules.Erasure where
| Span :
  Std.U64 →
  Option Std.U64 →
  alloc.vec.Vec Std.U8 →
  prepare.rules.Erasure
| One : alloc.vec.Vec Std.U8 → prepare.rules.Erasure

/-- [chain_locked::prepare::wire::Partial]
    Source: 'locked/src/prepare/wire.rs' -/
structure prepare.wire.Partial where
  head : prepare.wire.Head
  total : Std.Usize
  pieces : alloc.collections.btree.map.BTreeMap Std.Usize (alloc.vec.Vec
    Std.U8) Global

/-- [chain_locked::prepare::wire::Arrivals]
    Source: 'locked/src/prepare/wire.rs' -/
@[reducible]
def _root_.chain_locked.prepare.wire.Arrivals :=
  alloc.collections.btree.map.BTreeMap Std.U64 prepare.wire.Partial Global

/-- [chain_locked::prepare::wire::Pipe]
    Source: 'locked/src/prepare/wire.rs' -/
structure prepare.wire.Pipe where
  out : alloc.vec.Vec (alloc.collections.vec_deque.VecDeque (prepare.wire.Head
    × bytes.bytes.Bytes × Std.Usize) Global)
  credit : Std.U64
  pumped : Std.U64
  next : Std.Usize
  refused : alloc.vec.Vec (Option Std.U64)

/-- [chain_locked::record::Board]
    Source: 'locked/src/record.rs' -/
structure record.Board where
  running : bytes.bytes.Bytes
  retired : Bool
  next : bytes.bytes.Bytes

/-- [chain_locked::record::After]
    Source: 'locked/src/record.rs' -/
structure record.After where
  height : Std.U64
  board : record.Board
  locked : Bool

/-- [chain_locked::record::Settled]
    Source: 'locked/src/record.rs' -/
structure record.Settled where
  recorded : Option (Array Std.U8 64#usize)
  retired : Bool
  turn : Bool
  write : Option (record.Board × record.Board)

/-- [chain_locked::record::Records]
    Source: 'locked/src/record.rs' -/
structure record.Records where
  blocks : alloc.collections.btree.map.BTreeMap (Array Std.U8 48#usize)
    record.After Global
  committee : Option chain_core.committee.Committee
  cards : alloc.collections.btree.map.BTreeMap Std.U64 bytes.bytes.Bytes Global
  stored : (Std.U64 × record.Board)
  asked : Option Std.U64

end chain_locked
