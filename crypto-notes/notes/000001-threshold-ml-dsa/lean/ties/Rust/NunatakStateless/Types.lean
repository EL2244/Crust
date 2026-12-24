-- Written by code/translate.sh from the crate nunatak-stateless. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Nunatak.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak_stateless

/-- [nunatak_stateless::adder::Role]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[discriminant isize]
inductive adder.Role where
| Dealer : adder.Role
| First : adder.Role
| Second : adder.Role

/-- [nunatak_stateless::adder::Plan]
    Source: 'nunatak-stateless/src/adder.rs' -/
structure adder.Plan where
  low : Std.Usize
  top : Std.Usize
  digits : alloc.vec.Vec Std.Usize
  nodes : alloc.vec.Vec (alloc.vec.Vec Std.Usize)

/-- [nunatak_stateless::adder::Wire]
    Source: 'nunatak-stateless/src/adder.rs' -/
structure adder.Wire where
  half : Array (alloc.vec.Vec Std.U64) 2#usize

/-- [nunatak_stateless::adder::Lin]
    Source: 'nunatak-stateless/src/adder.rs' -/
structure adder.Lin where
  wires : alloc.vec.Vec Std.Usize
  coefs : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  constant : alloc.vec.Vec Std.U64

/-- [nunatak_stateless::adder::Rel]
    Source: 'nunatak-stateless/src/adder.rs' -/
structure adder.Rel where
  products : alloc.vec.Vec Std.U32
  factors : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  linear : alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [nunatak_stateless::adder::Halves]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Halves := Array (alloc.vec.Vec Std.U64) 2#usize

/-- [nunatak_stateless::adder::Planes]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Planes := alloc.vec.Vec (alloc.vec.Vec Std.U64)

/-- [nunatak_stateless::adder::Opened]
    Source: 'nunatak-stateless/src/adder.rs' -/
@[reducible]
def _root_.nunatak_stateless.adder.Opened := alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize)

/-- [nunatak_stateless::wiped::Words]
    Source: 'nunatak-stateless/src/wiped.rs' -/
@[reducible]
def _root_.nunatak_stateless.wiped.Words := alloc.vec.Vec Std.U64

/-- [nunatak_stateless::adder::Adder]
    Source: 'nunatak-stateless/src/adder.rs' -/
structure adder.Adder where
  plan : adder.Plan
  role : adder.Role
  words : Std.Usize
  seed_a : Array Std.U8 32#usize
  seed_b : Array Std.U8 32#usize
  stream_a : mldsa.keccak.Stream
  stream_b : mldsa.keccak.Stream
  wires : alloc.vec.Vec adder.Wire
  index_a : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  index_b : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  r : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  a : alloc.vec.Vec Std.Usize
  mono : alloc.vec.Vec (alloc.vec.Vec Std.Usize)
  pre : alloc.vec.Vec Std.Usize
  g : alloc.vec.Vec adder.Lin
  p : alloc.vec.Vec adder.Lin
  products : alloc.vec.Vec ((alloc.vec.Vec Std.Usize) × Std.Usize)
  pending : alloc.vec.Vec (adder.Lin × Std.Usize × wiped.Words)
  opened : alloc.vec.Vec (alloc.vec.Vec ((alloc.vec.Vec Std.U64) × Std.Usize))
  carry_mask : Std.Usize
  top_products : alloc.vec.Vec Std.Usize
  eta : alloc.vec.Vec Std.Usize
  top_open : alloc.vec.Vec (alloc.vec.Vec Std.U64)
  out : alloc.vec.Vec Std.U64
  inbox : wiped.Words
  «at» : Std.Usize
  rel : Array (Array adder.Rel 2#usize) 3#usize
  malformed : Bool

/-- [nunatak_stateless::check::Lanes]
    Source: 'nunatak-stateless/src/check.rs' -/
structure check.Lanes where
  shape : nunatak.proof.Shape
  factors : alloc.vec.Vec Std.U8
  linear : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::check::Chain]
    Source: 'nunatak-stateless/src/check.rs' -/
structure check.Chain where
  salt : Array Std.U8 32#usize
  prover_view : Array Std.U8 64#usize
  state : Array Std.U8 64#usize

/-- [nunatak_stateless::wiped::Bytes]
    Source: 'nunatak-stateless/src/wiped.rs' -/
@[reducible]
def _root_.nunatak_stateless.wiped.Bytes := alloc.vec.Vec Std.U8

/-- [nunatak_stateless::Abort]
    Source: 'nunatak-stateless/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| Order : Abort
| Link : Abort
| Fact : Abort
| Proof : Abort
| Tag : Abort
| Claim : Abort
| Verify : Abort
| Cache : Abort
| Key : Abort
| Unapproved : Abort

/-- [nunatak_stateless::check::Proof]
    Source: 'nunatak-stateless/src/check.rs' -/
structure check.Proof where
  levels : wiped.Bytes
  coins : wiped.Bytes

/-- [nunatak_stateless::coordinator::Status]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
@[discriminant isize]
inductive coordinator.Status where
| Going : coordinator.Status
| Signed : alloc.vec.Vec Std.U8 → coordinator.Status
| Failed : coordinator.Status

/-- [nunatak_stateless::link::Fact]
    Source: 'nunatak-stateless/src/link.rs' -/
@[discriminant isize]
inductive link.Fact where
| Rounding : Std.U32 → alloc.vec.Vec Std.U8 → link.Fact
| Low : Std.U32 → Std.U32 → link.Fact
| High : Std.U32 → link.Fact

/-- [nunatak_stateless::coordinator::Holding]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
structure coordinator.Holding where
  fact : link.Fact
  cookie : Array (Option (Array Std.U8 32#usize)) 4#usize
  «from» : Array (Array (Option (Array Std.U8 32#usize)) 4#usize) 4#usize

/-- [nunatak_stateless::link::Reported]
    Source: 'nunatak-stateless/src/link.rs' -/
structure link.Reported where
  fact : link.Fact
  cookie : Array Std.U8 32#usize
  directed : Array (Array Std.U8 32#usize) 4#usize

/-- [nunatak_stateless::link::Reply]
    Source: 'nunatak-stateless/src/link.rs' -/
structure link.Reply where
  answers : Array Std.U8 64#usize
  out : Array (Option (alloc.vec.Vec Std.U8)) 3#usize
  report : alloc.vec.Vec link.Reported
  signature : Option (alloc.vec.Vec Std.U8)
  done : Bool

/-- [nunatak_stateless::link::Proof]
    Source: 'nunatak-stateless/src/link.rs' -/
@[discriminant isize]
inductive link.Proof where
| Cookie : Array Std.U8 32#usize → link.Proof
| Pair : Array Std.U8 32#usize → Array Std.U8 32#usize → link.Proof

/-- [nunatak_stateless::link::Given]
    Source: 'nunatak-stateless/src/link.rs' -/
structure link.Given where
  fact : link.Fact
  proof : link.Proof

/-- [nunatak_stateless::link::Delivery]
    Source: 'nunatak-stateless/src/link.rs' -/
structure link.Delivery where
  inbox : Array (Option (alloc.vec.Vec Std.U8)) 3#usize
  slots : Array (Option (Array Std.U8 64#usize)) 6#usize

/-- [nunatak_stateless::link::Kind]
    Source: 'nunatak-stateless/src/link.rs' -/
@[discriminant isize]
inductive link.Kind where
| Nonces : link.Kind
| Attempts : link.Kind

/-- [nunatak_stateless::link::Session]
    Source: 'nunatak-stateless/src/link.rs' -/
structure link.Session where
  kind : link.Kind
  plan : Std.U8
  roles : Array Std.Usize 3#usize
  message : alloc.vec.Vec Std.U8
  items : alloc.vec.Vec (Std.U32 × Std.U32)

/-- [nunatak_stateless::coordinator::Current]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
structure coordinator.Current where
  session : link.Session
  given : Array (alloc.vec.Vec link.Given) 3#usize
  exchanges : Std.Usize
  told : Array (alloc.vec.Vec link.Fact) 3#usize
  round : Std.Usize
  view : Array Std.U8 64#usize
  deliveries : Array (alloc.vec.Vec link.Delivery) 3#usize
  done : Array Bool 3#usize
  replies : Array (Option link.Reply) 3#usize
  asked : Array Bool 3#usize
  sent : Array (Array Std.U8 64#usize) 3#usize
  replay : Array Bool 3#usize

/-- [nunatak_stateless::link::Request]
    Source: 'nunatak-stateless/src/link.rs' -/
@[discriminant isize]
inductive link.Request where
| Start : link.Session → alloc.vec.Vec link.Given → link.Request
| Next : Array Std.U8 64#usize → link.Delivery → link.Request
| Replay :
  link.Session →
  alloc.vec.Vec link.Given →
  alloc.vec.Vec link.Delivery →
  link.Request

/-- [nunatak_stateless::coordinator::Counts]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
structure coordinator.Counts where
  sessions : Std.Usize
  nonce_sessions : Std.Usize
  rounds : Std.Usize
  attempts : Std.Usize
  failed_triples : Std.Usize
  replays : Std.Usize

/-- [nunatak_stateless::coordinator::Coordinator]
    Source: 'nunatak-stateless/src/coordinator.rs' -/
structure coordinator.Coordinator where
  kd : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  message : alloc.vec.Vec Std.U8
  «public» : mldsa.verify.PublicKey
  plan : Std.U8
  live : Std.Usize
  spare : Std.Usize
  attempts : Std.Usize
  order : alloc.vec.Vec (Array Std.Usize 3#usize)
  triple : Std.Usize
  sessions_in_triple : Std.Usize
  jars : alloc.vec.Vec coordinator.Holding
  current : Option coordinator.Current
  before : Std.Usize
  status : coordinator.Status
  failed : alloc.vec.Vec (Array Std.Usize 3#usize)
  refusals : alloc.vec.Vec (Std.Usize × Abort)
  sessions_cap : Std.Usize
  passes : Std.Usize
  fresh : Array Std.U8 32#usize
  stamped : Std.U64
  draws : Array (Array Std.U8 4#usize) 4#usize
  counts : coordinator.Counts

/-- [nunatak_stateless::link::Stop]
    Source: 'nunatak-stateless/src/link.rs' -/
structure link.Stop where
  reason : Abort
  answers : Array Std.U8 64#usize

/-- [nunatak_stateless::keys::Keys]
    Source: 'nunatak-stateless/src/keys.rs' -/
structure keys.Keys where
  me : Std.Usize
  kd : Array Std.U8 64#usize
  seeds : Array (Array Std.U8 32#usize) 4#usize
  pair : Array (Array Std.U8 32#usize) 4#usize
  lacks : Array Bool 4#usize
  names : Array (Array Std.U8 64#usize) 4#usize
  cookie : Array Std.U8 32#usize
  pieces : Array (alloc.vec.Vec Std.U32) 4#usize
  pk : alloc.vec.Vec Std.U8
  «public» : mldsa.verify.PublicKey
  t0 : alloc.vec.Vec Std.I32
  key_tags : Array (Array (alloc.vec.Vec (Array Std.U32 9#usize)) 4#usize)
    4#usize
  rules : Std.U32

/-- [nunatak_stateless::keys::Dealing]
    Source: 'nunatak-stateless/src/keys.rs' -/
structure keys.Dealing where
  pieces : Array (alloc.vec.Vec Std.U32) 4#usize
  seeds : Array (Array Std.U8 32#usize) 4#usize
  pair : Array (Array (Array Std.U8 32#usize) 4#usize) 4#usize
  cookies : Array (Array Std.U8 32#usize) 4#usize

/-- [nunatak_stateless::party::NonceHeld]
    Source: 'nunatak-stateless/src/party.rs' -/
structure party.NonceHeld where
  nu : Std.U32
  g : alloc.vec.Vec Std.U8
  y : Array (alloc.vec.Vec Std.U32) 4#usize
  xi : Array (alloc.vec.Vec Std.U32) 4#usize
  dither : Array (alloc.vec.Vec Std.U8) 4#usize

/-- [nunatak_stateless::party::Attempt]
    Source: 'nunatak-stateless/src/party.rs' -/
structure party.Attempt where
  nu : Std.U32
  a : Std.U32
  nonce : Std.Usize
  w1 : alloc.vec.Vec Std.U8
  c_tilde : alloc.vec.Vec Std.U8
  c : Array Std.U32 256#usize
  ct0 : alloc.vec.Vec Std.I32
  show2 : alloc.vec.Vec Std.U32
  own2 : alloc.vec.Vec Std.U32

/-- [nunatak_stateless::party::Run]
    Source: 'nunatak-stateless/src/party.rs' -/
structure party.Run where
  session : link.Session
  role : nunatak_stateless.adder.Role
  me : Std.Usize
  parties : Array Std.Usize 3#usize
  mu : Array Std.U8 64#usize
  view : Array Std.U8 64#usize
  round : Std.Usize
  exchanges : Std.Usize
  words : Std.Usize
  adder : nunatak_stateless.adder.Adder
  sent : Array (Option (alloc.vec.Vec Std.U8)) 3#usize
  done : Bool
  nonces : alloc.vec.Vec party.NonceHeld
  xi2 : alloc.vec.Vec (Array (alloc.vec.Vec Std.U32) 4#usize)
  top_view : Array Std.U8 64#usize
  salt : Array Std.U8 32#usize
  dealer_salt : Array Std.U8 32#usize
  other_pair : (nunatak.field.Gf256 × nunatak.field.Gf256)
  other_coins : wiped.Bytes
  other_view : Array Std.U8 64#usize
  dealer_pair : (nunatak.field.Gf256 × nunatak.field.Gf256)
  dealer_coins : wiped.Bytes
  eta_mac : Array Std.U8 32#usize
  dealer_tags : alloc.vec.Vec (Array Std.U32 9#usize)
  attempts : alloc.vec.Vec party.Attempt
  passes : alloc.vec.Vec (Option Std.Usize)
  report : alloc.vec.Vec link.Fact
  reported_until : Std.Usize
  signature : Option (alloc.vec.Vec Std.U8)

/-- [nunatak_stateless::party::Party]
    Source: 'nunatak-stateless/src/party.rs' -/
structure party.Party where
  keys : nunatak_stateless.keys.Keys
  cache : Option party.Run

/-- [nunatak_stateless::wiped::Values]
    Source: 'nunatak-stateless/src/wiped.rs' -/
@[reducible]
def _root_.nunatak_stateless.wiped.Values := alloc.vec.Vec Std.U32

/-- [nunatak_stateless::pieces::Masks]
    Source: 'nunatak-stateless/src/pieces.rs' -/
structure pieces.Masks where
  mask : alloc.vec.Vec Std.I32
  mask2 : alloc.vec.Vec Std.I32
  dither2 : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::sign::Low]
    Source: 'nunatak-stateless/src/sign.rs' -/
@[discriminant isize]
inductive sign.Low where
| Pass : sign.Low
| Window : Std.Usize → sign.Low
| Hints : sign.Low

/-- [nunatak_stateless::pieces::Nonce]
    Source: 'nunatak-stateless/src/pieces.rs' -/
structure pieces.Nonce where
  y : alloc.vec.Vec Std.U32
  dither : alloc.vec.Vec Std.U8

/-- [nunatak_stateless::reference::Whole]
    Source: 'nunatak-stateless/src/reference.rs' -/
structure reference.Whole where
  seeds : Array (Array Std.U8 32#usize) 4#usize
  s : alloc.vec.Vec Std.U32
  kd : Array Std.U8 64#usize

/-- [nunatak_stateless::reference::NonceSum]
    Source: 'nunatak-stateless/src/reference.rs' -/
structure reference.NonceSum where
  pieces : Array nunatak_stateless.pieces.Nonce 4#usize
  g : alloc.vec.Vec Std.U8
  xi : alloc.vec.Vec Std.U32
  shift : alloc.vec.Vec Std.U64

/-- [nunatak_stateless::reference::Attempt]
    Source: 'nunatak-stateless/src/reference.rs' -/
structure reference.Attempt where
  masks : Array pieces.Masks 4#usize
  w1 : alloc.vec.Vec Std.U8
  c_tilde : alloc.vec.Vec Std.U8
  c : Array Std.U32 256#usize
  cs1 : alloc.vec.Vec Std.U32
  psi2 : alloc.vec.Vec Std.U32
  low : sign.Low

/-- [nunatak_stateless::reference::Outcome]
    Source: 'nunatak-stateless/src/reference.rs' -/
@[discriminant isize]
inductive reference.Outcome where
| Fails : reference.Outcome
| Signs : alloc.vec.Vec Std.U8 → Std.U32 → reference.Outcome
| Broken : reference.Outcome

end nunatak_stateless
