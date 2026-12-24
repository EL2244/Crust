-- Written by code/translate.sh from the crate nunatak. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace nunatak

/-- [nunatak::adder::Side]
    Source: 'nunatak/src/adder.rs' -/
inductive adder.Side where
| Nonce : adder.Side
| Commit : adder.Side
| BandNonce : adder.Side
| BandCommit : adder.Side
def _root_.nunatak.adder.Side.read_discriminant (x : adder.Side) : Std.Isize :=
  match x with
  | adder.Side.Nonce .. => 0#isize
  | adder.Side.Commit .. => 1#isize
  | adder.Side.BandNonce .. => 2#isize
  | adder.Side.BandCommit .. => 3#isize
instance adder.Side.discriminant : Discriminant (adder.Side) Std.Isize := ⟨adder.Side.read_discriminant⟩

/-- [nunatak::adder::Planes]
    Source: 'nunatak/src/adder.rs' -/
structure adder.Planes where
  words : Std.Usize
  data : alloc.vec.Vec Std.U64

/-- [nunatak::adder::Draw]
    Source: 'nunatak/src/adder.rs' -/
structure adder.Draw where
  carry : adder.Planes
  product : adder.Planes
  mask : adder.Planes
  masked : adder.Planes

/-- [nunatak::adder::Dealt]
    Source: 'nunatak/src/adder.rs' -/
structure adder.Dealt where
  carry : adder.Planes
  product : adder.Planes
  masked : adder.Planes

/-- [nunatak::adder::Shares]
    Source: 'nunatak/src/adder.rs' -/
structure adder.Shares where
  a : adder.Planes
  product : adder.Planes
  mask : adder.Planes
  masked : adder.Planes

/-- [nunatak::adder::Evaluator]
    Source: 'nunatak/src/adder.rs' -/
structure adder.Evaluator where
  side : adder.Side
  first : Bool
  shares : adder.Shares
  r : adder.Planes
  carry : alloc.vec.Vec Std.U64
  opened : adder.Planes
  done : Std.Usize

/-- [nunatak::adder::Proof]
    Source: 'nunatak/src/adder.rs' -/
inductive adder.Proof where
| Dealer : adder.Proof
| First : adder.Proof
def _root_.nunatak.adder.Proof.read_discriminant (x : adder.Proof) : Std.Isize :=
  match x with
  | adder.Proof.Dealer .. => 0#isize
  | adder.Proof.First .. => 1#isize
instance adder.Proof.discriminant : Discriminant (adder.Proof) Std.Isize := ⟨adder.Proof.read_discriminant⟩

/-- [nunatak::adder::Part]
    Source: 'nunatak/src/adder.rs' -/
structure adder.Part where
  factors : adder.Planes
  linear : adder.Planes

/-- [nunatak::field::Gf256]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Gf256 := Array Std.U64 4#usize

/-- [nunatak::engine::OldNonce]
    Source: 'nunatak/src/engine.rs' -/
structure engine.OldNonce where
  sid : Array Std.U8 64#usize
  number : Std.U32

/-- [nunatak::Roles]
    Source: 'nunatak/src/lib.rs' -/
structure Roles where
  dealer : Std.Usize
  first : Std.Usize
  second : Std.Usize

/-- [nunatak::engine::Plan]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Plan where
  roles : Roles
  fresh : Std.Usize
  old : alloc.vec.Vec engine.OldNonce
  attempts : alloc.vec.Vec Std.Usize

/-- [nunatak::engine::Keys]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Keys where
  party : Std.Usize
  pair : Array (Array Std.U8 32#usize) 3#usize
  s1 : Array (alloc.vec.Vec Std.U32) 3#usize
  s2 : Array (alloc.vec.Vec Std.U32) 3#usize
  a : mldsa.ring.Matrix
  tr : Array Std.U8 64#usize

/-- [nunatak::pieces::NoncePiece]
    Source: 'nunatak/src/pieces.rs' -/
structure pieces.NoncePiece where
  y : alloc.vec.Vec Std.U32
  dither : alloc.vec.Vec Std.U8

/-- [nunatak::pieces::AttemptPiece]
    Source: 'nunatak/src/pieces.rs' -/
structure pieces.AttemptPiece where
  mask : alloc.vec.Vec Std.I32
  mask2 : alloc.vec.Vec Std.I32
  dither2 : alloc.vec.Vec Std.U8

/-- [nunatak::proof::Shape]
    Source: 'nunatak/src/proof.rs' -/
structure proof.Shape where
  products : alloc.vec.Vec Std.U32

/-- [nunatak::engine::Dealing]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Dealing where
  side : adder.Side
  ia : adder.Planes
  ib : adder.Planes
  draw : adder.Draw
  mask2 : adder.Planes
  dealt : adder.Dealt

/-- [nunatak::engine::Coins]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Coins where
  weights : Array Std.U8 32#usize
  points : alloc.vec.Vec field.Gf256

/-- [nunatak::proof::Coin]
    Source: 'nunatak/src/proof.rs' -/
inductive proof.Coin (F : Type) where
| Weights : Array Std.U8 32#usize → proof.Coin F
| Oracle : Array Std.U8 64#usize → Array Std.U8 64#usize → proof.Coin F
| Point : F → proof.Coin F
def _root_.nunatak.proof.Coin.read_discriminant {F : Type} (x : proof.Coin F) : Std.Isize :=
  match x with
  | proof.Coin.Weights .. => 0#isize
  | proof.Coin.Oracle .. => 1#isize
  | proof.Coin.Point .. => 2#isize
instance proof.Coin.discriminant {F : Type} : Discriminant (proof.Coin F) Std.Isize := ⟨proof.Coin.read_discriminant⟩

/-- [nunatak::engine::Chain]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Chain where
  salt : Array Std.U8 32#usize
  sid : Array Std.U8 64#usize
  digests : alloc.vec.Vec Std.U8

/-- [nunatak::Abort]
    Source: 'nunatak/src/lib.rs' -/
inductive Abort where
| Malformed : Abort
| Order : Abort
| Mac : Abort
| Tag : Abort
| Proof : Abort
| Used : Abort
| Verify : Abort
| Key : Abort
def _root_.nunatak.Abort.read_discriminant (x : Abort) : Std.Isize :=
  match x with
  | Abort.Malformed .. => 0#isize
  | Abort.Order .. => 1#isize
  | Abort.Mac .. => 2#isize
  | Abort.Tag .. => 3#isize
  | Abort.Proof .. => 4#isize
  | Abort.Used .. => 5#isize
  | Abort.Verify .. => 6#isize
  | Abort.Key .. => 7#isize
instance Abort.discriminant : Discriminant (Abort) Std.Isize := ⟨Abort.read_discriminant⟩

/-- [nunatak::proof::Side]
    Source: 'nunatak/src/proof.rs' -/
structure proof.Side (F : Type) (Clause0_Base : Type) where
  products : alloc.vec.Vec Std.U32
  slots : Std.Usize
  table : alloc.vec.Vec Clause0_Base
  linear : alloc.vec.Vec Clause0_Base
  weighted : Bool
  omega : alloc.vec.Vec F
  lanes : alloc.vec.Vec F
  vector : alloc.vec.Vec F
  shares : alloc.vec.Vec F
  eta : F
  blocks : alloc.vec.Vec Std.Usize
  done : Std.Usize

/-- [nunatak::proof::First]
    Source: 'nunatak/src/proof.rs' -/
structure proof.First (F : Type) (Clause0_Base : Type) where
  side : proof.Side F Clause0_Base

/-- Trait declaration: [nunatak::field::Scalar]
    Source: 'nunatak/src/field.rs' -/
structure field.Scalar (Self : Type) where
  coremarkerCopyInst : core.marker.Copy Self
  zeroizeZeroizeInst : zeroize.Zeroize Self
  zero : Result Self
  one : Result Self
  add : Self → Self → Result Self
  sub : Self → Self → Result Self
  mul : Self → Self → Result Self
  is_zero : Self → Result Bool

/-- Trait declaration: [nunatak::field::Field]
    Source: 'nunatak/src/field.rs' -/
structure field.Field (Self : Type) (Self_Base : Type) where
  BYTES : Result Std.Usize
  coremarkerCopyInst : core.marker.Copy Self
  corecmpEqInst : core.cmp.Eq Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  ScalarInst : field.Scalar Self_Base
  zero : Result Self
  one : Result Self
  add : Self → Self → Result Self
  sub : Self → Self → Result Self
  neg : Self → Result Self
  mul : Self → Self → Result Self
  inv : Self → Result Self
  is_zero : Self → Result Bool
  node : Std.U32 → Result Self
  is_node : Self → Result Bool
  embed : Self_Base → Result Self
  scale : Self → Self_Base → Result Self
  draw : mldsa.keccak.Stream → Result (Self × mldsa.keccak.Stream)
  coin : mldsa.keccak.Stream → Result (Self × mldsa.keccak.Stream)
  weights : Array Std.U8 32#usize → Std.Usize → Result (alloc.vec.Vec Self)
  oracle_weights : Array Std.U8 64#usize → Array Std.U8 64#usize → Std.Usize →
    Result (alloc.vec.Vec Self)
  point : Array Std.U8 64#usize → Slice Std.U8 → Result Self
  to_bytes : Self → Slice Std.U8 → Result (Slice Std.U8)
  from_bytes : Slice Std.U8 → Result (Option Self)

/-- [nunatak::proof::Prover]
    Source: 'nunatak/src/proof.rs' -/
structure proof.Prover (F : Type) (Clause0_Base : Type) where
  products : alloc.vec.Vec Std.U32
  u : alloc.vec.Vec Clause0_Base
  v : alloc.vec.Vec Clause0_Base
  omega : alloc.vec.Vec F
  lanes : alloc.vec.Vec F
  us : alloc.vec.Vec F
  vs : alloc.vec.Vec F
  blocks : alloc.vec.Vec Std.Usize
  done : Std.Usize

/-- [nunatak::engine::DealerRun]
    Source: 'nunatak/src/engine.rs' -/
structure engine.DealerRun where
  prover : proof.Prover field.Gf256 Std.U8
  with_v1 : mldsa.keccak.Stream
  with_v2 : mldsa.keccak.Stream
  chain : engine.Chain
  levels : alloc.vec.Vec Std.U8

/-- [nunatak::tags::Chi]
    Source: 'nunatak/src/tags.rs' -/
structure tags.Chi where
  values : alloc.vec.Vec Std.U32

/-- [nunatak::engine::Deal]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Deal where
  plan : engine.Plan
  sid : Array Std.U8 64#usize
  ka : Array Std.U8 32#usize
  kb : Array Std.U8 32#usize
  nonce : Option engine.Dealing
  commit : engine.Dealing

/-- [nunatak::engine::Views]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Views where
  n1 : Option adder.Shares
  n2 : Option adder.Shares
  c1 : adder.Shares
  c2 : adder.Shares

/-- [nunatak::engine::Prepared]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Prepared where
  sid : Array Std.U8 64#usize
  plan : engine.Plan
  rounding : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  masked : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  tags : alloc.vec.Vec Std.U8

/-- [nunatak::engine::Held]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Held where
  shares : adder.Shares

/-- [nunatak::proof::Second]
    Source: 'nunatak/src/proof.rs' -/
structure proof.Second (F : Type) (Clause0_Base : Type) where
  side : proof.Side F Clause0_Base

/-- [nunatak::engine::Signer]
    Source: 'nunatak/src/engine.rs' -/
structure engine.Signer where
  first : Bool
  sid : Array Std.U8 64#usize
  plan : engine.Plan
  common : Array Std.U8 32#usize
  a : mldsa.ring.Matrix
  old_rounding : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  swap : (field.Gf256 × field.Gf256)
  last : Array Std.U8 32#usize
  swapped : Bool
  peer_final : (field.Gf256 × field.Gf256)
  shown_tags : alloc.vec.Vec field.Gf256
  tags : alloc.vec.Vec Std.U8
  nonce : Option adder.Evaluator
  commit_held : Option engine.Held
  commit : Option adder.Evaluator
  nonce_got : adder.Planes
  commit_got : adder.Planes
  done : Std.Usize
  sent : Std.Usize
  prover : Option (proof.Prover field.Gf256 Std.U8)
  verifier : Option (proof.Second field.Gf256 Std.U8)
  own_coins : alloc.vec.Vec (proof.Coin field.Gf256)
  own_keys : (field.Gf256 × (alloc.vec.Vec field.Gf256))
  peer_coins : engine.Coins
  levels_sent : Std.Usize
  peer_levels : Std.Usize
  shown : Std.Usize
  level_sizes : alloc.vec.Vec Std.Usize
  with_v1 : mldsa.keccak.Stream
  with_v2 : mldsa.keccak.Stream
  with_p : mldsa.keccak.Stream
  peer_ok : Bool
  transcript : alloc.vec.Vec Std.U8
  count_sent : Std.U32
  count_got : Std.U32
  ended : Bool
  peer_ended : Bool
  failed : Bool

/-- [nunatak::engine::DealerCheck]
    Source: 'nunatak/src/engine.rs' -/
structure engine.DealerCheck where
  v2 : proof.Second field.Gf256 Std.U8
  with_p : mldsa.keccak.Stream
  «at» : Std.Usize

/-- [nunatak::field::Fq11]
    Source: 'nunatak/src/field.rs' -/
@[reducible]
def _root_.nunatak.field.Fq11 := Array Std.U32 11#usize

/-- [nunatak::keygen::Job]
    Source: 'nunatak/src/keygen.rs' -/
inductive keygen.Job where
| Generate : Roles → keygen.Job
| Import : keygen.Job
def _root_.nunatak.keygen.Job.read_discriminant (x : keygen.Job) : Std.Isize :=
  match x with
  | keygen.Job.Generate .. => 0#isize
  | keygen.Job.Import .. => 1#isize
instance keygen.Job.discriminant : Discriminant (keygen.Job) Std.Isize := ⟨keygen.Job.read_discriminant⟩

/-- [nunatak::keygen::Share]
    Source: 'nunatak/src/keygen.rs' -/
structure keygen.Share where
  party : Std.Usize
  keys : Array (Array Std.U8 32#usize) 3#usize
  s1 : Array (alloc.vec.Vec Std.U32) 3#usize
  s2 : Array (alloc.vec.Vec Std.U32) 3#usize
  pk : alloc.vec.Vec Std.U8
  t0 : alloc.vec.Vec Std.U32
  salts : Array (Array Std.U8 32#usize) 3#usize
  «seal» : Array Std.U8 64#usize

/-- [nunatak::keygen::Work]
    Source: 'nunatak/src/keygen.rs' -/
structure keygen.Work where
  digits : Array (alloc.vec.Vec Std.U32) 3#usize
  dealt1 : alloc.vec.Vec Std.U32
  dealt2 : alloc.vec.Vec Std.U32
  d1 : alloc.vec.Vec Std.U32
  finals : Array (Array field.Fq11 3#usize) 3#usize
  chains : Array (alloc.vec.Vec Std.U8) 3#usize
  early : Array (alloc.vec.Vec Std.U8) 3#usize

/-- [nunatak::keygen::Keygen]
    Source: 'nunatak/src/keygen.rs' -/
structure keygen.Keygen where
  job : keygen.Job
  party : Std.Usize
  step : Std.Usize
  own : Array Std.U8 32#usize
  nonce : Array Std.U8 32#usize
  heard : Array (Array (alloc.vec.Vec Std.U8) 3#usize) 2#usize
  held : Array (Array Std.U8 64#usize) 3#usize
  keys : Array (Array Std.U8 32#usize) 3#usize
  sid : Array Std.U8 64#usize
  pieces : Array (alloc.vec.Vec Std.U32) 3#usize
  work : keygen.Work
  rho : Array Std.U8 32#usize
  t : alloc.vec.Vec Std.U32
  pk : alloc.vec.Vec Std.U8
  t0 : alloc.vec.Vec Std.U32

/-- [nunatak::keygen::Listed]
    Source: 'nunatak/src/keygen.rs' -/
structure keygen.Listed where
  state : keygen.Keygen
  keys : Array (alloc.vec.Vec Std.U8) 3#usize

/-- [nunatak::keygen::Bound]
    Source: 'nunatak/src/keygen.rs' -/
structure keygen.Bound where
  state : keygen.Keygen
  digest : Array Std.U8 64#usize

/-- [nunatak::keygen::Messages]
    Source: 'nunatak/src/keygen.rs' -/
structure keygen.Messages where
  digests : alloc.vec.Vec Std.U8
  levels : alloc.vec.Vec Std.U8

/-- [nunatak::online::KeyHeld]
    Source: 'nunatak/src/online.rs' -/
structure online.KeyHeld where
  own1 : alloc.vec.Vec Std.U32
  own2 : alloc.vec.Vec Std.U32
  common1 : alloc.vec.Vec Std.U32
  common2 : alloc.vec.Vec Std.U32
  t0 : alloc.vec.Vec Std.U32
  pk : mldsa.verify.PublicKey

/-- [nunatak::online::BatchHeld]
    Source: 'nunatak/src/online.rs' -/
structure online.BatchHeld where
  sid : Array Std.U8 64#usize
  key_tags : alloc.vec.Vec (Array Std.U32 9#usize)
  chi : tags.Chi
  key_masks : alloc.vec.Vec (Array Std.U32 9#usize)
  mac_key : Array Std.U8 32#usize

/-- [nunatak::online::Held]
    Source: 'nunatak/src/online.rs' -/
structure online.Held where
  attempt : Std.U32
  xi : Array (alloc.vec.Vec Std.U32) 2#usize
  dither : Array (alloc.vec.Vec Std.U8) 2#usize
  mask : Array (alloc.vec.Vec Std.I32) 2#usize
  rounding : alloc.vec.Vec Std.U8
  xi2 : Array (alloc.vec.Vec Std.U32) 2#usize
  eta : alloc.vec.Vec Std.U8
  masked : alloc.vec.Vec Std.U8
  eta_tag : field.Gf256
  nonce_tag : Array Std.U32 9#usize
  commit_tag : Array Std.U32 9#usize
  eta_key : (field.Gf256 × field.Gf256)
  nonce_mask : Array Std.U32 9#usize
  commit_mask : Array Std.U32 9#usize

/-- [nunatak::online::Transcript]
    Source: 'nunatak/src/online.rs' -/
structure online.Transcript where
  bytes : alloc.vec.Vec Std.U8

/-- [nunatak::online::Attempt]
    Source: 'nunatak/src/online.rs' -/
structure online.Attempt where
  sid : Array Std.U8 64#usize
  tr : Array Std.U8 64#usize
  log : online.Transcript
  held : online.Held

/-- [nunatak::online::Started]
    Source: 'nunatak/src/online.rs' -/
structure online.Started where
  «at» : online.Attempt
  mu : Array Std.U8 64#usize

/-- [nunatak::online::Responses]
    Source: 'nunatak/src/online.rs' -/
structure online.Responses where
  nonce : Array (alloc.vec.Vec Std.U32) 2#usize
  commit : Array (alloc.vec.Vec Std.U32) 2#usize

/-- [nunatak::online::Opened]
    Source: 'nunatak/src/online.rs' -/
structure online.Opened where
  «at» : online.Attempt
  mu : Array Std.U8 64#usize
  c_tilde : Array Std.U8 64#usize
  c : Array Std.U32 256#usize
  w1 : alloc.vec.Vec Std.U32
  high : alloc.vec.Vec Std.U32
  own : online.Responses

/-- [nunatak::online::Step3]
    Source: 'nunatak/src/online.rs' -/
inductive online.Step3 where
| Closed : alloc.vec.Vec Std.U8 → online.Step3
| Opened : online.Opened → alloc.vec.Vec Std.U8 → online.Step3
def _root_.nunatak.online.Step3.read_discriminant (x : online.Step3) : Std.Isize :=
  match x with
  | online.Step3.Closed .. => 0#isize
  | online.Step3.Opened .. => 1#isize
instance online.Step3.discriminant : Discriminant (online.Step3) Std.Isize := ⟨online.Step3.read_discriminant⟩

/-- [nunatak::online::Answered]
    Source: 'nunatak/src/online.rs' -/
structure online.Answered where
  «at» : online.Attempt
  c : Array Std.U32 256#usize
  w1 : alloc.vec.Vec Std.U32
  own : online.Responses

/-- [nunatak::online::Other]
    Source: 'nunatak/src/online.rs' -/
structure online.Other where
  nonce : alloc.vec.Vec Std.U32
  commit : alloc.vec.Vec Std.U32
  tag : Array Std.U32 9#usize
  dither : alloc.vec.Vec Std.U32
  mask : alloc.vec.Vec Std.I32

/-- [nunatak::party::Secret]
    Source: 'nunatak/src/party.rs' -/
structure party.Secret where
  pair : Array (Array Std.U8 32#usize) 3#usize
  s1 : Array (alloc.vec.Vec Std.U32) 3#usize
  s2 : Array (alloc.vec.Vec Std.U32) 3#usize
  salts : Array (Array Std.U8 32#usize) 3#usize

/-- [nunatak::party::Batch]
    Source: 'nunatak/src/party.rs' -/
structure party.Batch where
  sid : Array Std.U8 64#usize
  roles : Roles
  key_tags : alloc.vec.Vec (Array Std.U32 9#usize)

/-- [nunatak::party::NonceMark]
    Source: 'nunatak/src/party.rs' -/
structure party.NonceMark where
  «name» : engine.OldNonce
  roles : Roles
  rounding : alloc.vec.Vec Std.U8
  spent : Bool
  busy : Bool

/-- [nunatak::party::AttemptTags]
    Source: 'nunatak/src/party.rs' -/
structure party.AttemptTags where
  eta : Array Std.U8 32#usize
  nonce : Array Std.U32 9#usize
  commit : Array Std.U32 9#usize

/-- [nunatak::party::AttemptMark]
    Source: 'nunatak/src/party.rs' -/
structure party.AttemptMark where
  batch : Std.Usize
  number : Std.U32
  nonce : Std.Usize
  masked : alloc.vec.Vec Std.U8
  tags : party.AttemptTags
  used : Bool
  _fill : Array Std.U8 3#usize

/-- [nunatak::party::Preparing]
    Source: 'nunatak/src/party.rs' -/
inductive party.Preparing where
| Begun : engine.Plan → Array Std.U8 32#usize → party.Preparing
| Asked : engine.Plan → alloc.vec.Vec Std.U8 → party.Preparing
| Joined :
  engine.Plan →
  Array Std.U8 32#usize →
  Array Std.U8 32#usize →
  party.Preparing
| Running : engine.Plan → engine.Signer → party.Preparing
def _root_.nunatak.party.Preparing.read_discriminant (x : party.Preparing) : Std.Isize :=
  match x with
  | party.Preparing.Begun .. => 0#isize
  | party.Preparing.Asked .. => 1#isize
  | party.Preparing.Joined .. => 2#isize
  | party.Preparing.Running .. => 3#isize
instance party.Preparing.discriminant : Discriminant (party.Preparing) Std.Isize := ⟨party.Preparing.read_discriminant⟩

/-- [nunatak::party::Step]
    Source: 'nunatak/src/party.rs' -/
inductive party.Step where
| Started : Std.Usize → online.Started → party.Step
| Opened : Std.Usize → online.Opened → party.Step
| Answered : Std.Usize → online.Answered → party.Step
| Done : party.Step
def _root_.nunatak.party.Step.read_discriminant (x : party.Step) : Std.Isize :=
  match x with
  | party.Step.Started .. => 0#isize
  | party.Step.Opened .. => 1#isize
  | party.Step.Answered .. => 2#isize
  | party.Step.Done .. => 3#isize
instance party.Step.discriminant : Discriminant (party.Step) Std.Isize := ⟨party.Step.read_discriminant⟩

/-- [nunatak::party::Signing]
    Source: 'nunatak/src/party.rs' -/
structure party.Signing where
  formatted : alloc.vec.Vec Std.U8
  width : Std.Usize
  roles : Roles
  steps : alloc.vec.Vec party.Step
  key : online.KeyHeld
  batches : alloc.vec.Vec (Std.Usize × online.BatchHeld)
  released : Bool

/-- [nunatak::party::Maker]
    Source: 'nunatak/src/party.rs' -/
structure party.Maker where
  pair : Array (Array Std.U8 32#usize) 3#usize

/-- [nunatak::party::Approval]
    Source: 'nunatak/src/party.rs' -/
structure party.Approval where
  tr : Array Std.U8 64#usize
  roles : Roles
  formatted : alloc.vec.Vec Std.U8
  released : Bool
  maker : party.Maker

/-- [nunatak::party::Party]
    Source: 'nunatak/src/party.rs' -/
structure party.Party where
  number : Std.Usize
  secret : party.Secret
  pk : alloc.vec.Vec Std.U8
  «public» : mldsa.verify.PublicKey
  t0 : alloc.vec.Vec Std.U32
  «seal» : Array Std.U8 64#usize
  batches : alloc.vec.Vec party.Batch
  nonces : alloc.vec.Vec party.NonceMark
  attempts : alloc.vec.Vec party.AttemptMark
  preparing : Option party.Preparing
  signing : Option party.Signing
  made : Std.U64
  seen : alloc.vec.Vec (Array Std.U8 64#usize)

/-- [nunatak::party::Signed]
    Source: 'nunatak/src/party.rs' -/
inductive party.Signed where
| Send : alloc.vec.Vec Std.U8 → party.Signed
| Signature : alloc.vec.Vec Std.U8 → party.Signed
def _root_.nunatak.party.Signed.read_discriminant (x : party.Signed) : Std.Isize :=
  match x with
  | party.Signed.Send .. => 0#isize
  | party.Signed.Signature .. => 1#isize
instance party.Signed.discriminant : Discriminant (party.Signed) Std.Isize := ⟨party.Signed.read_discriminant⟩

/-- [nunatak::party::Item]
    Source: 'nunatak/src/party.rs' -/
structure party.Item where
  kind : Std.U8
  pos : Std.Usize
  «name» : Option ((Array Std.U8 64#usize) × Std.U32)
  body : alloc.vec.Vec Std.U8

end nunatak
