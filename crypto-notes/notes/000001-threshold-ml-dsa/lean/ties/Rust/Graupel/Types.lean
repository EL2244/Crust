-- Written by code/translate.sh from the crate graupel. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.GraupelFhe.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel

/-- Trait declaration: [graupel::assembled::Circuit]
    Source: 'graupel/core/src/assembled.rs' -/
structure assembled.Circuit (Self : Type) (Self_Block : Type) (Self_Attempt :
  Type) where
  evaluate : Self → Slice Std.U16 → Result Self_Block
  bounds : Self → Self_Block → Result (alloc.vec.Vec Std.U8)
  digest : Self → Self_Block → Result (Array Std.U8 64#usize)
  nonces : Self → Self_Block → Result (Slice Std.U32)
  attempt : Self → Self_Block → Std.Usize → Result (Self_Attempt × Self_Block)
  statistic : Self → Self_Attempt → Array Std.I64 256#usize → Array Std.I64
    128#usize → Result graupel_fhe.opening.Ciphertext
  reject_bit : Self → Self_Attempt → Array Bool 32#usize → Result
    graupel_fhe.opening.Ciphertext

/-- [graupel::assembled::Assembled]
    Source: 'graupel/core/src/assembled.rs' -/
structure assembled.Assembled (C : Type) where
  circuit : C
  reader : graupel_fhe.nonce.NonceReader
  lock : graupel_fhe.lock.Lock
  ring : graupel_fhe.opening.Ring

/-- Trait declaration: [graupel::engine::Engine]
    Source: 'graupel/core/src/engine.rs' -/
structure engine.Engine (Self : Type) (Self_Block : Type) (Self_Attempt : Type)
  where
  evaluate : Self → Slice Std.U16 → Result Self_Block
  bounds : Self → Self_Block → Result (alloc.vec.Vec Std.U8)
  digest : Self → Self_Block → Result (Array Std.U8 64#usize)
  nonce_shares : Self → Self_Block → Slice Std.U32 → Bool → Result
    (zeroize.Zeroizing (alloc.vec.Vec Std.U128))
  attempt : Self → Self_Block → Std.Usize → Result (Self_Attempt × Self_Block)
  statistic : Self → Self_Attempt → Array Std.I64 256#usize → Array Std.I64
    128#usize → Result graupel_fhe.opening.Ciphertext
  reject_bit : Self → Self_Attempt → Array Bool 32#usize → Result
    graupel_fhe.opening.Ciphertext
  lock_products : Self → graupel_fhe.opening.Ciphertext →
    graupel_fhe.opening.Ciphertext → Bool → Result (Array
    graupel_fhe.opening.Ciphertext 5#usize)

/-- [graupel::Abort]
    Source: 'graupel/core/src/lib.rs' -/
@[discriminant isize]
inductive Abort where
| Malformed : Abort
| BadTask : Abort
| WrongTable : Abort
| OwnEntryChanged : Abort
| BadOpening : Abort
| NoiseTooLarge : Abort
| AttemptUsed : Abort
| Disagreement : Abort
| WrongBatch : Abort
| NotApproved : Abort
| NotMarked : Abort
| BadTag : Abort
| SharesInconsistent : Abort
| SharesFalse : Abort

/-- [graupel::session::Task]
    Source: 'graupel/core/src/session.rs' -/
structure session.Task where
  id : Array Std.U8 64#usize
  blocks : Std.Usize
  signers : alloc.vec.Vec Std.U8

/-- [graupel::fips::PublicKey]
    Source: 'graupel/core/src/fips.rs' -/
structure fips.PublicKey where
  bytes : Array Std.U8 1952#usize
  a : mldsa.ring.Matrix
  tr : Array Std.U8 64#usize

/-- [graupel::coordinator::Started]
    Source: 'graupel/core/src/coordinator.rs' -/
structure coordinator.Started where
  task : session.Task
  key : fips.PublicKey

/-- [graupel::key::GroupKey]
    Source: 'graupel/core/src/key.rs' -/
structure key.GroupKey where
  handle : Array Std.U8 64#usize
  threshold : Std.U8
  parties : Std.U8
  public_key : Array Std.U8 1952#usize
  table : Array Std.U8 64#usize

/-- [graupel::coordinator::CommitmentsListed]
    Source: 'graupel/core/src/coordinator.rs' -/
structure coordinator.CommitmentsListed where
  started : coordinator.Started
  commitments : alloc.vec.Vec Std.U8

/-- [graupel::coordinator::OpenersListed]
    Source: 'graupel/core/src/coordinator.rs' -/
structure coordinator.OpenersListed where
  started : coordinator.Started

/-- [graupel::pick::Offsets]
    Source: 'graupel/core/src/pick.rs' -/
structure pick.Offsets where
  entries : alloc.vec.Vec (Array Std.U16 768#usize)

/-- [graupel::coordinator::Batch]
    Source: 'graupel/core/src/coordinator.rs' -/
structure coordinator.Batch where
  task : session.Task
  id : Array Std.U8 64#usize
  key : fips.PublicKey
  offsets : pick.Offsets
  reply : alloc.vec.Vec Std.U8
  unused : alloc.vec.Vec Bool

/-- [graupel::coordinator::Requested]
    Source: 'graupel/core/src/coordinator.rs' -/
structure coordinator.Requested where
  batch : coordinator.Batch
  mu : Array Std.U8 64#usize
  attempts : alloc.vec.Vec Std.U8

/-- [graupel::pick::Pick]
    Source: 'graupel/core/src/pick.rs' -/
structure pick.Pick where
  offset : Std.Usize
  w1 : alloc.vec.Vec Std.I64
  c_tilde : Array Std.U8 48#usize
  c : Array Std.I64 256#usize

/-- [graupel::coordinator::Live]
    Source: 'graupel/core/src/coordinator.rs' -/
structure coordinator.Live where
  number : Std.Usize
  pick : graupel.pick.Pick

/-- [graupel::coordinator::Picked]
    Source: 'graupel/core/src/coordinator.rs' -/
structure coordinator.Picked where
  batch : coordinator.Batch
  id : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize
  live : alloc.vec.Vec coordinator.Live

/-- [graupel::session::Prepared]
    Source: 'graupel/core/src/session.rs' -/
structure session.Prepared where
  number : Std.Usize
  commitments : alloc.vec.Vec Std.U8
  sum : zeroize.Zeroizing (alloc.vec.Vec Std.U64)

/-- [graupel::coordinator::Returned]
    Source: 'graupel/core/src/coordinator.rs' -/
structure coordinator.Returned where
  picked : coordinator.Picked

/-- [graupel::lock::Layout]
    Source: 'graupel/core/src/lock.rs' -/
structure lock.Layout where
  bits : Std.U32
  own : Std.Usize
  count : Std.Usize

/-- [graupel::key::KeyShare]
    Source: 'graupel/core/src/key.rs' -/
structure key.KeyShare where
  group : key.GroupKey
  party : Std.U8
  share : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  pair_keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  coin_key : zeroize.Zeroizing (Array Std.U8 32#usize)
  order : Std.U64
  committee : Array Std.U8 64#usize
  origin : Array Std.U8 64#usize
  mark : Bool

/-- [graupel::lock::Context]
    Source: 'graupel/core/src/lock.rs' -/
structure lock.Context where
  batch : Array Std.U8 64#usize
  attempt : Std.Usize
  c_tilde : Array Std.U8 48#usize
  v : Std.U64

/-- [graupel::sharing::Weighted]
    Source: 'graupel/core/src/sharing.rs' -/
structure sharing.Weighted where
  slots : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  first : Bool

/-- [graupel::pads::Pads]
    Source: 'graupel/core/src/pads.rs' -/
structure pads.Pads where
  signers : alloc.vec.Vec Std.U8
  place : Std.Usize
  keys : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [graupel::party::Signer]
    Source: 'graupel/core/src/party.rs' -/
structure party.Signer where
  task : session.Task
  key_id : Array Std.U8 64#usize
  place : Std.Usize
  party : Std.U8
  key : fips.PublicKey
  table : Array Std.U8 64#usize
  share : sharing.Weighted
  pads : graupel.pads.Pads
  coin_key : zeroize.Zeroizing (Array Std.U8 32#usize)
  fresh : zeroize.Zeroizing (Array Std.U8 48#usize)
  key_file : alloc.vec.Vec Std.U8

/-- [graupel::table::Table]
    Source: 'graupel/core/src/table.rs' -/
structure table.Table (E : Type) where
  hash : Array Std.U8 64#usize
  engine : E
  ring : graupel_fhe.opening.Ring
  signing_row : graupel_fhe.opening.Ciphertext
  zero_rows : Array graupel_fhe.opening.Ciphertext 3#usize

/-- [graupel::party::CoinCommitted]
    Source: 'graupel/core/src/party.rs' -/
structure party.CoinCommitted where
  signer : party.Signer
  commitment : Array Std.U8 64#usize
  opener : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [graupel::party::CoinOpened]
    Source: 'graupel/core/src/party.rs' -/
structure party.CoinOpened where
  signer : party.Signer
  commitments : alloc.vec.Vec Std.U8
  opener : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [graupel::party::Own]
    Source: 'graupel/core/src/party.rs' -/
structure party.Own (E : Type) (Clause0_Block : Type) (Clause0_Attempt : Type)
  where
  y : zeroize.Zeroizing (alloc.vec.Vec Std.U64)
  opener : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  ciphertexts : Clause0_Attempt

/-- [graupel::party::NoncesCommitted]
    Source: 'graupel/core/src/party.rs' -/
structure party.NoncesCommitted (E : Type) (Clause0_Block : Type)
  (Clause0_Attempt : Type) where
  signer : party.Signer
  batch : Array Std.U8 64#usize
  commitments : alloc.vec.Vec Std.U8
  own : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt)

/-- [graupel::party::Entries]
    Source: 'graupel/core/src/party.rs' -/
structure party.Entries where
  commitments : alloc.vec.Vec Std.U8
  hidden : alloc.vec.Vec Std.U8

/-- [graupel::sampler::Noise]
    Source: 'graupel/core/src/sampler.rs' -/
structure sampler.Noise where
  last : Std.I64
  bits : Std.U32

/-- [graupel::party::Batch]
    Source: 'graupel/core/src/party.rs' -/
structure party.Batch (E : Type) (Clause0_Block : Type) (Clause0_Attempt :
  Type) where
  signer : party.Signer
  offsets : pick.Offsets
  id : Array Std.U8 64#usize
  view : Array Std.U8 64#usize
  «public» : alloc.vec.Vec session.Prepared
  own : alloc.vec.Vec (party.Own E Clause0_Block Clause0_Attempt)
  used : alloc.vec.Vec Bool

/-- [graupel::party::WOpened]
    Source: 'graupel/core/src/party.rs' -/
structure party.WOpened (E : Type) (Clause0_Block : Type) (Clause0_Attempt :
  Type) where
  batch : party.Batch E Clause0_Block Clause0_Attempt
  mu : Array Std.U8 64#usize
  view : Array Std.U8 64#usize
  openers : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  attempts : alloc.vec.Vec Std.U8

/-- [graupel::party::Approval]
    Source: 'graupel/core/src/party.rs' -/
structure party.Approval where
  key : Array Std.U8 64#usize
  signers : alloc.vec.Vec Std.U8
  formatted : alloc.vec.Vec Std.U8

/-- [graupel::party::Refused]
    Source: 'graupel/core/src/party.rs' -/
structure party.Refused (E : Type) (Clause0_Block : Type) (Clause0_Attempt :
  Type) where
  batch : party.Batch E Clause0_Block Clause0_Attempt
  abort : Abort

/-- [graupel::party::Live]
    Source: 'graupel/core/src/party.rs' -/
structure party.Live where
  number : Std.Usize
  pick : graupel.pick.Pick
  statistic : graupel_fhe.opening.Ciphertext
  source : Array Std.U8 64#usize

/-- [graupel::party::StatisticShared]
    Source: 'graupel/core/src/party.rs' -/
structure party.StatisticShared (E : Type) (Clause0_Block : Type)
  (Clause0_Attempt : Type) where
  batch : party.Batch E Clause0_Block Clause0_Attempt
  view : Array Std.U8 64#usize
  live : alloc.vec.Vec party.Live

end graupel
