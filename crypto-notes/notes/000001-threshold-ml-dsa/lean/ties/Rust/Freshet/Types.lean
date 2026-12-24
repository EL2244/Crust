-- Written by code/translate.sh from the crate freshet. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Nilas.Funs
import Rust.RangeKeys.Funs
import Rust.QuorumLock.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace freshet

/-- [freshet::table::Terms]
    Source: 'freshet/src/table.rs' -/
structure table.Terms where
  note : alloc.vec.Vec Std.U8
  first : Std.U64
  views : Std.Usize
  span : Std.Usize
  keys : alloc.vec.Vec Std.U8

/-- [freshet::members::Members]
    Source: 'freshet/src/members.rs' -/
structure members.Members where
  frame : Array Std.U8 61#usize
  keys : alloc.vec.Vec Std.U8
  hash : Array Std.U8 64#usize

/-- [freshet::card::Carded]
    Source: 'freshet/src/card.rs' -/
structure card.Carded where
  tab : Array Std.U8 64#usize
  terms : table.Terms
  keys : alloc.vec.Vec mldsa.verify.PublicKey

/-- [freshet::setting::Setting]
    Source: 'freshet/src/setting.rs' -/
structure setting.Setting where
  n : Std.Usize
  f : Std.Usize
  t : Std.Usize
  slots : Std.Usize
  degree : Std.Usize
  groups : Std.Usize
  bits : Std.U32
  span : Std.Usize
  nonce_second : Array Std.I32 6#usize
  inverses : alloc.vec.Vec Std.U32

/-- [freshet::Abort]
    Source: 'freshet/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| Members : Abort
| Table : Abort
| View : Abort
| Nonces : Abort
| Message : Abort
| Voted : Abort
| Signature : Abort
| Session : Abort
| Dealers : Abort
| Quorum : Abort
| Opening : Abort
| Columns : Abort

/-- [freshet::lock::Ballot]
    Source: 'freshet/src/lock.rs' -/
structure lock.Ballot where
  check : alloc.vec.Vec Std.U8
  spice : alloc.vec.Vec Std.U8
  row : alloc.vec.Vec (Array Std.U32 9#usize)
  tags : alloc.vec.Vec Std.U8

/-- [freshet::lock::Tally]
    Source: 'freshet/src/lock.rs' -/
structure lock.Tally where
  lock : Std.U8
  dig : Array Std.U8 64#usize
  ballots : alloc.vec.Vec (Option freshet.lock.Ballot)
  present : Array Bool 200#usize
  rejects : alloc.vec.Vec (Array Bool 200#usize)
  compared : Array Bool 200#usize
  opened : alloc.vec.Vec (Array Std.U32 9#usize)
  fits : Array Bool 200#usize
  judged : Array Bool 200#usize
  tests : Std.Usize

/-- [freshet::finalization::Shares]
    Source: 'freshet/src/finalization.rs' -/
structure finalization.Shares where
  dig : Array Std.U8 64#usize
  tally : lock.Tally
  values : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  clear : alloc.vec.Vec Bool
  failed : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  met : Std.Usize
  spent : Std.Usize
  decodings : Std.Usize

/-- [freshet::table::Table]
    Source: 'freshet/src/table.rs' -/
structure table.Table where
  setting : freshet.setting.Setting
  tab : Array Std.U8 64#usize
  terms : table.Terms
  base : alloc.vec.Vec Std.U32
  keys : alloc.vec.Vec mldsa.verify.PublicKey
  extend : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  bytes : alloc.vec.Vec Std.U8
  entries : Std.Usize

/-- [freshet::table::Entry]
    Source: 'freshet/src/table.rs' -/
structure table.Entry where
  nonce : Std.U32
  shift : Std.U16
  w1 : Array (Array Std.U32 256#usize) 6#usize

/-- [freshet::notarization::Challenge]
    Source: 'freshet/src/notarization.rs' -/
structure notarization.Challenge where
  place : Std.Usize
  entry : table.Entry
  mu : Array Std.U8 64#usize
  c_tilde : Array Std.U8 64#usize
  c : Array Std.U32 256#usize

/-- [freshet::notarization::Opened]
    Source: 'freshet/src/notarization.rs' -/
structure notarization.Opened where
  tab : Array Std.U8 64#usize
  dig : Array Std.U8 64#usize
  salt : Array Std.U8 48#usize
  message : alloc.vec.Vec Std.U8
  n : Std.Usize

/-- [freshet::holding::Holding]
    Source: 'freshet/src/holding.rs' -/
structure holding.Holding where
  me : Std.Usize
  tab : Array Std.U8 64#usize
  bytes : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  keys : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U32 256#usize))
  records : Std.Usize
  first : alloc.vec.Vec (Array Std.U8 64#usize)
  second : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [freshet::notarization::Rows]
    Source: 'freshet/src/notarization.rs' -/
structure notarization.Rows where
  tab : Array Std.U8 64#usize
  tally : lock.Tally

/-- [freshet::notarization::Claim]
    Source: 'freshet/src/notarization.rs' -/
structure notarization.Claim where
  tab : Array Std.U8 64#usize
  dig : Array Std.U8 64#usize
  poly : alloc.vec.Vec (Array Std.U32 9#usize)
  salt : Array Std.U8 48#usize
  message : alloc.vec.Vec Std.U8
  n : Std.Usize

/-- [freshet::prepare::coordinator::Fault]
    Source: 'freshet/src/prepare/coordinator.rs' -/
@[discriminant isize]
inductive prepare.coordinator.Fault where
| TooFew : prepare.coordinator.Fault
| BadLot : Std.U8 → prepare.coordinator.Fault
| Request : prepare.coordinator.Fault

/-- [freshet::prepare::coordinator::Examined]
    Source: 'freshet/src/prepare/coordinator.rs' -/
structure prepare.coordinator.Examined where
  deal : Array Std.U8 64#usize
  dealer : Std.U8
  passes : Bool
  caught : Bool
  openings : alloc.vec.Vec Std.U8
  misfits : alloc.vec.Vec Std.U8

/-- [freshet::prepare::shape::Group]
    Source: 'freshet/src/prepare/shape.rs' -/
structure prepare.shape.Group where
  setting : freshet.setting.Setting
  members : freshet.members.Members
  basis : nilas.list.Basis

/-- [freshet::prepare::shape::Shape]
    Source: 'freshet/src/prepare/shape.rs' -/
structure prepare.shape.Shape where
  note : alloc.vec.Vec Std.U8
  first : Std.U64
  views : Std.Usize
  span : Std.Usize
  spare_nonces : Std.Usize
  spare_keys : Std.Usize
  attempt : Std.U8

/-- [freshet::prepare::coordinator::Checking]
    Source: 'freshet/src/prepare/coordinator.rs' -/
structure prepare.coordinator.Checking where
  shape : prepare.shape.Shape
  sid : Array Std.U8 64#usize
  lives : alloc.vec.Vec Std.U8
  keys : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  fronts : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  backs : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  out : alloc.vec.Vec Bool
  named : alloc.vec.Vec Std.U8

/-- [freshet::prepare::deal::Points]
    Source: 'freshet/src/prepare/deal.rs' -/
structure prepare.deal.Points where
  low : alloc.vec.Vec Std.U32
  high : alloc.vec.Vec Std.U32

/-- [freshet::prepare::lot::Sorted]
    Source: 'freshet/src/prepare/lot.rs' -/
structure prepare.lot.Sorted where
  keys : alloc.vec.Vec Std.Usize
  spare : alloc.vec.Vec Std.Usize
  kept : alloc.vec.Vec Std.Usize

/-- [freshet::prepare::coordinator::Counted]
    Source: 'freshet/src/prepare/coordinator.rs' -/
structure prepare.coordinator.Counted where
  dealt : prepare.coordinator.Checking
  dealers : alloc.vec.Vec Std.U8
  deal : Array Std.U8 64#usize
  sorted : alloc.vec.Vec prepare.lot.Sorted

/-- [freshet::prepare::spares::Slots]
    Source: 'freshet/src/prepare/spares.rs' -/
structure prepare.spares.Slots where
  weights : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  scale : alloc.vec.Vec Std.U32

/-- [freshet::prepare::coordinator::Judging]
    Source: 'freshet/src/prepare/coordinator.rs' -/
structure prepare.coordinator.Judging where
  counted : prepare.coordinator.Counted
  seeds : alloc.vec.Vec Std.U32
  senders : alloc.vec.Vec Std.U32
  sums : alloc.vec.Vec (alloc.vec.Vec Std.U32)
  slots : prepare.spares.Slots

/-- [freshet::prepare::label::Drawn]
    Source: 'freshet/src/prepare/label.rs' -/
structure prepare.label.Drawn where
  x1 : Array (Array Std.I32 256#usize) 5#usize
  x2 : Array (Array Std.I32 256#usize) 6#usize
  bytes : Array Std.U8 48#usize
  values : alloc.vec.Vec Std.U32

/-- [freshet::prepare::lot::Formed]
    Source: 'freshet/src/prepare/lot.rs' -/
structure prepare.lot.Formed where
  body : alloc.vec.Vec Std.U8
  digest : Array Std.U8 64#usize
  drawn : prepare.label.Drawn

/-- [freshet::prepare::party::Plan]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Plan where
  passing : alloc.vec.Vec Std.U8
  makers : alloc.vec.Vec Std.U8
  sums : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)

/-- [freshet::prepare::coordinator::Planned]
    Source: 'freshet/src/prepare/coordinator.rs' -/
structure prepare.coordinator.Planned where
  counted : prepare.coordinator.Counted
  plan : prepare.party.Plan
  digest : Array Std.U8 64#usize
  openings : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [freshet::steer::Steer]
    Source: 'freshet/src/steer.rs' -/
structure steer.Steer where
  columns : Array (Array (Array Std.U32 256#usize) 6#usize) 2#usize
  turned : alloc.vec.Vec (Array Std.U16 768#usize)

/-- [freshet::prepare::coordinator::Tabling]
    Source: 'freshet/src/prepare/coordinator.rs' -/
structure prepare.coordinator.Tabling where
  planned : prepare.coordinator.Planned
  keys : alloc.vec.Vec Std.U8
  opened : alloc.vec.Vec Std.U8
  masters : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  steer : freshet.steer.Steer

/-- [freshet::prepare::deal::Dealing]
    Source: 'freshet/src/prepare/deal.rs' -/
structure prepare.deal.Dealing where
  low : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  high : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  digests : alloc.vec.Vec Std.U8
  back : alloc.vec.Vec Std.U8

/-- [freshet::prepare::echo::Links]
    Source: 'freshet/src/prepare/echo.rs' -/
structure prepare.echo.Links where
  me : Std.Usize
  out : alloc.vec.Vec (Array Std.U8 98#usize)
  back : alloc.vec.Vec (Array Std.U8 98#usize)
  heard : alloc.vec.Vec Bool

/-- [freshet::prepare::party::Greeted]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Greeted where
  group : Array Std.U8 96#usize
  me : Std.Usize
  life : Array Std.U8 64#usize
  once : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [freshet::prepare::party::Session]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Session where
  group : Array Std.U8 96#usize
  me : Std.Usize
  shape : prepare.shape.Shape
  sid : Array Std.U8 64#usize

/-- [freshet::prepare::party::Joined]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Joined where
  session : prepare.party.Session
  lives : alloc.vec.Vec Std.U8
  once : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))
  keys : alloc.vec.Vec Std.U8

/-- [freshet::prepare::party::Held]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Held where
  low : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  high : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  digests : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  headers : alloc.vec.Vec (Array Std.U8 64#usize)
  links : prepare.echo.Links
  sieves : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 98#usize))
  rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))

/-- [freshet::prepare::party::Deal]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Deal where
  front : alloc.vec.Vec Std.U8
  back : alloc.vec.Vec Std.U8
  parcels : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [freshet::prepare::party::Dealt]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Dealt where
  session : prepare.party.Session
  seeds : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 64#usize))
  keys : alloc.vec.Vec Std.U8
  lives : alloc.vec.Vec (Array Std.U8 64#usize)
  held : prepare.party.Held
  verdicts : alloc.vec.Vec Std.U8
  complaints : alloc.vec.Vec (alloc.vec.Vec Std.U8)

/-- [freshet::prepare::party::Keys]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Keys where
  digests : alloc.vec.Vec (Array Std.U8 64#usize)
  ciphertexts : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  secrets : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize))

/-- [freshet::prepare::party::Drawn]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Drawn where
  joined : prepare.party.Joined
  present : alloc.vec.Vec Std.Usize
  keys : prepare.party.Keys
  rnd : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  dealing : prepare.deal.Dealing

/-- [freshet::prepare::party::Checked]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Checked where
  session : prepare.party.Session
  held : prepare.party.Held

/-- [freshet::prepare::party::DealEchoed]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.DealEchoed where
  session : prepare.party.Session
  held : prepare.party.Held
  counted : alloc.vec.Vec Std.U8
  deal : Array Std.U8 64#usize

/-- [freshet::prepare::party::Spared]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Spared where
  earlier : prepare.party.DealEchoed
  sorted : alloc.vec.Vec prepare.lot.Sorted
  base : alloc.vec.Vec Std.U32

/-- [freshet::prepare::party::PlanEchoed]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.PlanEchoed where
  earlier : prepare.party.Spared
  plan : prepare.party.Plan
  digest : Array Std.U8 64#usize

/-- [freshet::prepare::party::Opened]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Opened where
  session : prepare.party.Session
  links : prepare.echo.Links
  digests : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  sorted : alloc.vec.Vec prepare.lot.Sorted
  base : alloc.vec.Vec Std.U32
  plan : prepare.party.Plan
  digest : Array Std.U8 64#usize
  keys : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  nonces : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  columns : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))
  rows : zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec Std.U32))

/-- [freshet::prepare::party::Finished]
    Source: 'freshet/src/prepare/party.rs' -/
structure prepare.party.Finished where
  table : freshet.table.Table
  holding : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  body : alloc.vec.Vec Std.U8

end freshet
