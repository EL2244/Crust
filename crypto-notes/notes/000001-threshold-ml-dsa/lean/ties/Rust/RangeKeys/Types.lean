-- Written by code/translate.sh from the crate range-keys. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Nilas.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace range_keys

/-- [range_keys::shape::Group]
    Source: 'range-keys/src/shape.rs' -/
structure shape.Group where
  list : nilas.list.List
  row : nilas.params.Row
  basis : nilas.list.Basis
  n : Std.Usize
  f : Std.Usize

/-- [range_keys::card::Carded]
    Source: 'range-keys/src/card.rs' -/
structure card.Carded where
  pk : alloc.vec.Vec Std.U8
  terms : nilas.certificate.Terms
  key : mldsa.verify.PublicKey

/-- [range_keys::Abort]
    Source: 'range-keys/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| List : Abort
| Terms : Abort
| Life : Abort
| Join : Abort
| Identity : Abort
| Dealers : Abort
| Quorum : Abort
| Index : Abort
| Sum : Abort
| Opening : Abort
| Budget : Abort
| Vouch : Abort

/-- [range_keys::coordinator::Fault]
    Source: 'range-keys/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Fault where
| TooFew : coordinator.Fault
| BadLot : Std.U8 → coordinator.Fault
| Request : coordinator.Fault
| Spoiled : coordinator.Fault

/-- [range_keys::coordinator::Stopped]
    Source: 'range-keys/src/coordinator.rs' -/
structure coordinator.Stopped (S : Type) where
  fault : coordinator.Fault
  named : alloc.vec.Vec Std.U8
  state : S

/-- [range_keys::shape::Shape]
    Source: 'range-keys/src/shape.rs' -/
structure shape.Shape where
  nonces : Std.Usize
  spare_nonces : Std.Usize
  spare_keys : Std.Usize

/-- [range_keys::coordinator::Opened]
    Source: 'range-keys/src/coordinator.rs' -/
structure coordinator.Opened where
  group : Array Std.U8 96#usize
  shape : range_keys.shape.Shape
  terms : nilas.certificate.Terms
  sid : Array Std.U8 64#usize
  lives : alloc.vec.Vec Std.U8
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [range_keys::coordinator::Checking]
    Source: 'range-keys/src/coordinator.rs' -/
structure coordinator.Checking where
  opened : coordinator.Opened
  replies : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  places : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  apart : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  out : alloc.vec.Vec Bool

/-- [range_keys::coordinator::Counted]
    Source: 'range-keys/src/coordinator.rs' -/
structure coordinator.Counted where
  opened : coordinator.Opened
  dealings : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  dealers : alloc.vec.Vec Std.U8
  deal : Array Std.U8 64#usize
  named : alloc.vec.Vec Std.U8

/-- [range_keys::keygen::Plan]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.Plan where
  passing : alloc.vec.Vec Std.U8
  makers : alloc.vec.Vec Std.U8
  sum : Array (Array Std.U32 256#usize) 6#usize
  marks : alloc.vec.Vec Std.U8

/-- [range_keys::coordinator::Planned]
    Source: 'range-keys/src/coordinator.rs' -/
structure coordinator.Planned where
  counted : coordinator.Counted
  plan : keygen.Plan
  digest : Array Std.U8 64#usize
  named : alloc.vec.Vec Std.U8

/-- [range_keys::coordinator::Sought]
    Source: 'range-keys/src/coordinator.rs' -/
structure coordinator.Sought where
  dealers : alloc.vec.Vec Std.U8
  lots : alloc.vec.Vec Std.Usize
  digests : alloc.vec.Vec Std.U8

/-- [range_keys::lot::Sorted]
    Source: 'range-keys/src/lot.rs' -/
structure lot.Sorted where
  key : Std.Usize
  spare : alloc.vec.Vec Std.Usize
  kept : alloc.vec.Vec Std.Usize

/-- [range_keys::lot::Layout]
    Source: 'range-keys/src/lot.rs' -/
structure lot.Layout where
  dealers : alloc.vec.Vec Std.U8
  kept : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  nonces : Std.Usize
  width : Std.Usize

/-- [range_keys::coordinator::Key]
    Source: 'range-keys/src/coordinator.rs' -/
structure coordinator.Key where
  counted : coordinator.Counted
  plan : Array Std.U8 64#usize
  layout : lot.Layout
  pk : alloc.vec.Vec Std.U8
  key : mldsa.verify.PublicKey
  named : alloc.vec.Vec Std.U8

/-- [range_keys::coordinator::Attempt]
    Source: 'range-keys/src/coordinator.rs' -/
structure coordinator.Attempt where
  plan : Array Std.U8 64#usize
  index : Std.Usize
  mu : Array Std.U8 64#usize
  sum : Array (Array Std.U32 256#usize) 6#usize
  challenge : Option nilas.challenge.Challenge
  named : alloc.vec.Vec Std.U8

/-- [range_keys::coordinator::Outcome]
    Source: 'range-keys/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Outcome where
| Signed : alloc.vec.Vec Std.U8 → alloc.vec.Vec Std.U8 → coordinator.Outcome
| Missed : coordinator.Outcome

/-- [range_keys::deal::Lots]
    Source: 'range-keys/src/deal.rs' -/
structure deal.Lots where
  values : alloc.vec.Vec Std.U32
  digests : alloc.vec.Vec Std.U8
  bodies : alloc.vec.Vec Std.U8

/-- [range_keys::echo::Links]
    Source: 'range-keys/src/echo.rs' -/
structure echo.Links where
  me : Std.Usize
  out : alloc.vec.Vec (Array Std.U8 32#usize)
  back : alloc.vec.Vec (Array Std.U8 32#usize)
  heard : alloc.vec.Vec Bool

/-- [range_keys::echo::Session]
    Source: 'range-keys/src/echo.rs' -/
structure echo.Session where
  group : Array Std.U8 96#usize
  shape : range_keys.shape.Shape
  terms : nilas.certificate.Terms
  sid : Array Std.U8 64#usize
  links : echo.Links

/-- [range_keys::judge::Complaint]
    Source: 'range-keys/src/judge.rs' -/
structure judge.Complaint where
  shape : range_keys.shape.Shape
  terms : nilas.certificate.Terms
  lives : alloc.vec.Vec Std.U8
  dealer : Std.Usize
  sender : Std.Usize
  keys : alloc.vec.Vec Std.U8
  signature : alloc.vec.Vec Std.U8
  header : alloc.vec.Vec Std.U8
  «seal» : alloc.vec.Vec Std.U8
  parcel : alloc.vec.Vec Std.U8
  seed : Array Std.U8 64#usize

/-- [range_keys::keygen::Identity]
    Source: 'range-keys/src/keygen.rs' -/
@[reducible]
def _root_.range_keys.keygen.Identity := nilas.certificate.Identity

/-- [range_keys::keygen::Greeted]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.Greeted where
  group : Array Std.U8 96#usize
  me : Std.Usize
  life : Array Std.U8 64#usize
  once : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [range_keys::keygen::Joined]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.Joined where
  group : Array Std.U8 96#usize
  me : Std.Usize
  shape : range_keys.shape.Shape
  terms : nilas.certificate.Terms
  sid : Array Std.U8 64#usize
  lives : alloc.vec.Vec Std.U8
  once : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))
  keys : alloc.vec.Vec Std.U8

/-- [range_keys::keygen::Holdings]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.Holdings where
  points : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  digests : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  headers : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [range_keys::keygen::Dealt]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.Dealt where
  session : echo.Session
  seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))
  keys : alloc.vec.Vec Std.U8
  once : alloc.vec.Vec (Array Std.U8 64#usize)
  held : keygen.Holdings

/-- [range_keys::keygen::Keys]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.Keys where
  digests : alloc.vec.Vec (Array Std.U8 64#usize)
  ciphertexts : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  secrets : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))

/-- [range_keys::keygen::Checked]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.Checked where
  session : echo.Session
  held : keygen.Holdings

/-- [range_keys::keygen::DealEchoed]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.DealEchoed where
  session : echo.Session
  held : keygen.Holdings
  counted : alloc.vec.Vec Std.U8
  deal : Array Std.U8 64#usize

/-- [range_keys::keygen::Spared]
    Source: 'range-keys/src/keygen.rs' -/
@[reducible]
def _root_.range_keys.keygen.Spared := keygen.DealEchoed

/-- [range_keys::keygen::PlanEchoed]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.PlanEchoed where
  earlier : keygen.DealEchoed
  plan : keygen.Plan
  digest : Array Std.U8 64#usize

/-- [range_keys::signer::Stage]
    Source: 'range-keys/src/signer.rs' -/
@[discriminant isize]
inductive signer.Stage where
| Fresh : signer.Stage
| Echoed : signer.Stage
| Held : signer.Stage
| Charged : signer.Stage

/-- [range_keys::signer::Nonce]
    Source: 'range-keys/src/signer.rs' -/
structure signer.Nonce where
  stage : signer.Stage
  share : alloc.vec.Vec Std.U32
  openings : alloc.vec.Vec Std.U32
  digests : Array Std.U8 64#usize
  mark : Array Std.U8 32#usize
  request : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  sum : alloc.vec.Vec Std.U8

/-- [range_keys::keygen::KeyOpened]
    Source: 'range-keys/src/keygen.rs' -/
structure keygen.KeyOpened where
  session : echo.Session
  plan : keygen.Plan
  digest : Array Std.U8 64#usize
  lots : alloc.vec.Vec Std.Usize
  digests : alloc.vec.Vec Std.U8
  share : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  layout : lot.Layout
  nonces : alloc.vec.Vec signer.Nonce

/-- [range_keys::signer::Signer]
    Source: 'range-keys/src/signer.rs' -/
structure signer.Signer where
  session : echo.Session
  plan : Array Std.U8 64#usize
  pk : alloc.vec.Vec Std.U8
  tr : Array Std.U8 64#usize
  share : alloc.vec.Vec (Array Std.U32 256#usize)
  layout : lot.Layout
  nonces : alloc.vec.Vec signer.Nonce
  ledger : nilas.ledger.Ledger

end range_keys
