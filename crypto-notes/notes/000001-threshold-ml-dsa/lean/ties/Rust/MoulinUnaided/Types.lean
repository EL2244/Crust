-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMPC.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

/-- [core::marker::PhantomData]
    Source: 'core/src/marker.rs' -/
@[reducible]
def _root_.moulin_unaided.core.marker.PhantomData (T : Type) := Unit

/-- [moulin_unaided::online::AttemptRows]
    Source: 'moulin/unaided/src/online.rs' -/
structure online.AttemptRows where
  digits : moulin_mpc.mac.Rows
  test : moulin_mpc.mac.Rows
  cells : moulin_mpc.mac.Rows
  cover : moulin_mpc.mac.Rows

/-- [moulin_unaided::online::Attempt]
    Source: 'moulin/unaided/src/online.rs' -/
structure online.Attempt where
  masked_w : alloc.vec.Vec moulin_core.field.Fp
  «public» : alloc.vec.Vec moulin_core.field.Fq
  y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  rows : online.AttemptRows

/-- [moulin_unaided::online::Loaded]
    Source: 'moulin/unaided/src/online.rs' -/
structure online.Loaded where
  key : moulin_core.fips.PublicKey
  table : moulin_core.pick.OffsetTable
  params : moulin_core.params.Params
  slots : alloc.vec.Vec moulin_core.field.Fp
  gram : alloc.vec.Vec moulin_core.field.Fp

/-- [moulin_unaided::placement::Placement]
    Source: 'moulin/unaided/src/placement.rs' -/
structure placement.Placement where
  layout : moulin_mpc.layout.Layout
  sets : alloc.vec.Vec moulin_mpc.mac.Placed
  copies : Std.Usize
  met : alloc.vec.Vec Std.U32
  copy_numbers : alloc.vec.Vec Std.U32
  twins : alloc.vec.Vec (Array Std.U32 2#usize)
  plain : alloc.vec.Vec Std.U32
  free : alloc.vec.Vec Std.U32
  twin_starts : alloc.vec.Vec Std.Usize
  free_starts : alloc.vec.Vec Std.Usize

/-- [moulin_unaided::load::Loading]
    Source: 'moulin/unaided/src/load.rs' -/
structure load.Loading where
  key : Std.Usize
  product : Std.Usize
  mt : moulin_mpc.program.Wires

/-- [moulin_unaided::batch::program::BatchProgram]
    Source: 'moulin/unaided/src/batch/program.rs' -/
structure batch.program.BatchProgram where
  params : moulin_core.params.Params
  round : Std.Usize
  sets : alloc.vec.Vec moulin_mpc.mac.Placed
  loading : load.Loading
  blocks : alloc.vec.Vec moulin_mpc.gadgets.NonceBlock
  noise : alloc.vec.Vec moulin_mpc.gadgets.Noise
  chosen : alloc.vec.Vec Std.Usize
  copies : moulin_mpc.program.Wires
  met : alloc.vec.Vec Std.Usize
  copied : moulin_mpc.program.Opened
  first_copies : alloc.vec.Vec Std.Usize

/-- [moulin_unaided::load::Kept]
    Source: 'moulin/unaided/src/load.rs' -/
structure load.Kept where
  rows : moulin_mpc.mac.Rows
  shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)

/-- [moulin_unaided::batch::program::Kept]
    Source: 'moulin/unaided/src/batch/program.rs' -/
structure batch.program.Kept where
  loaded : load.Kept
  attempts : alloc.vec.Vec (Std.Usize × online.AttemptRows)

/-- [moulin_unaided::batch::Phase]
    Source: 'moulin/unaided/src/batch.rs' -/
@[discriminant isize]
inductive batch.Phase where
| Nonces : batch.Phase
| Upload : batch.Phase
| Key : batch.Phase
| Products : batch.Phase
| Program : batch.Phase
| FinalCheck : Std.Usize → batch.Phase
| Load : batch.Phase
| Commit : batch.Phase
| Open : batch.Phase

/-- [moulin_unaided::sign::Prepared]
    Source: 'moulin/unaided/src/sign.rs' -/
structure sign.Prepared where
  channel : moulin_mpc.channel.Channel
  loaded : online.Loaded
  key_share : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  key_file : alloc.vec.Vec Std.U8
  attempts : alloc.vec.Vec (Option online.Attempt)

/-- [moulin_unaided::share::GroupKey]
    Source: 'moulin/unaided/src/share.rs' -/
structure share.GroupKey where
  committee : Array Std.U8 64#usize
  «name» : Array Std.U8 64#usize
  key : moulin_core.fips.PublicKey
  crs_seed : Array Std.U8 64#usize

/-- [moulin_unaided::batch::Batch]
    Source: 'moulin/unaided/src/batch.rs' -/
structure batch.Batch (E : Type) where
  channel : moulin_mpc.channel.Channel
  phase : batch.Phase
  placement : moulin_unaided.placement.Placement
  params : moulin_core.params.Params
  «public» : share.GroupKey
  key_file : alloc.vec.Vec Std.U8
  coins : moulin_mpc.coins.Coins
  prep : moulin_mpc.prep.Prep E
  stages : Option batch.program.BatchProgram
  kept : Option batch.program.Kept
  mod_p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  mod_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  lifted : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))
  check : moulin_mpc.check.MacCheck
  prepared : Option sign.Prepared

/-- [moulin_unaided::placement::Taken]
    Source: 'moulin/unaided/src/placement.rs' -/
@[reducible]
def _root_.moulin_unaided.placement.Taken := alloc.vec.Vec Bool

/-- [moulin_unaided::placement::Square]
    Source: 'moulin/unaided/src/placement.rs' -/
@[discriminant isize]
inductive placement.Square where
| Unasked : placement.Square
| Held : placement.Square
| Opened : placement.Square

/-- [moulin_unaided::placement::Region]
    Source: 'moulin/unaided/src/placement.rs' -/
structure placement.Region where
  count : Std.Usize
  square : placement.Square

/-- [moulin_unaided::placement::At]
    Source: 'moulin/unaided/src/placement.rs' -/
@[discriminant isize]
inductive placement.At where
| Next : placement.At
| Grid : Std.Usize → placement.At
| Spare : placement.At

/-- [moulin_unaided::placement::Set]
    Source: 'moulin/unaided/src/placement.rs' -/
structure placement.Set where
  rows : Std.Usize
  masks : Std.Usize
  «at» : placement.At

/-- [moulin_unaided::placement::Needs]
    Source: 'moulin/unaided/src/placement.rs' -/
structure placement.Needs where
  masks : Std.Usize
  sets : alloc.vec.Vec placement.Set
  twins : alloc.vec.Vec placement.Region
  plain : Std.Usize
  free : alloc.vec.Vec placement.Region
  tosses : Std.Usize
  attempts : Std.Usize

/-- [moulin_unaided::committee::Committee]
    Source: 'moulin/unaided/src/committee.rs' -/
@[reducible]
def _root_.moulin_unaided.committee.Committee := alloc.vec.Vec Std.U8

/-- [moulin_unaided::share::Share]
    Source: 'moulin/unaided/src/share.rs' -/
structure share.Share where
  «public» : share.GroupKey
  committee : moulin_unaided.committee.Committee
  index : Std.U8
  mod_p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  mod_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  keys : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [moulin_unaided::committee::Identity]
    Source: 'moulin/unaided/src/committee.rs' -/
structure committee.Identity where
  kem : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  coins : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  «public» : alloc.vec.Vec Std.U8

/-- [moulin_unaided::deal::Encapsulated]
    Source: 'moulin/unaided/src/deal.rs' -/
structure deal.Encapsulated where
  ciphertexts : alloc.vec.Vec Std.U8
  secrets : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [moulin_unaided::deal::Points]
    Source: 'moulin/unaided/src/deal.rs' -/
structure deal.Points where
  mod_p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  mod_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)

/-- [moulin_unaided::keygen::program::KeyTest]
    Source: 'moulin/unaided/src/keygen/program.rs' -/
structure keygen.program.KeyTest where
  candidates : alloc.vec.Vec moulin_mpc.program.Wires
  pairs : alloc.vec.Vec moulin_mpc.program.Wires
  ranges : moulin_mpc.gadgets.Comparisons
  in_range : moulin_mpc.program.Opened
  chosen : Array Std.Usize 2#usize
  masked : moulin_mpc.program.Opened
  tests : moulin_mpc.gadgets.Comparisons

/-- [moulin_unaided::keygen::program::KeygenProgram]
    Source: 'moulin/unaided/src/keygen/program.rs' -/
structure keygen.program.KeygenProgram where
  params : moulin_core.params.Params
  round : Std.Usize
  sets : alloc.vec.Vec moulin_mpc.mac.Placed
  dealt : moulin_mpc.program.Wires
  sum_masks : moulin_mpc.program.Wires
  masks : moulin_mpc.gadgets.Masks
  trit_sources : Array moulin_mpc.program.Wires 2#usize
  trits : moulin_mpc.gadgets.Trits
  s : moulin_mpc.program.Wires
  quotient_masks : moulin_mpc.program.Wires
  gram_masks : Array moulin_mpc.program.Wires 2#usize
  gram_products : moulin_mpc.program.Wires
  key_vector : moulin_mpc.program.Wires
  unscaled : moulin_mpc.program.Wires
  squares : moulin_mpc.program.Wires
  test : keygen.program.KeyTest
  shift : moulin_mpc.program.Opened

/-- [moulin_unaided::keygen::program::Kept]
    Source: 'moulin/unaided/src/keygen/program.rs' -/
structure keygen.program.Kept where
  conversion : moulin_mpc.mac.Rows
  seed : moulin_mpc.mac.Rows
  test_bits : moulin_mpc.mac.Rows
  t : moulin_mpc.mac.Rows
  shift : alloc.vec.Vec moulin_core.field.Fp

/-- [moulin_unaided::keygen::program::AfterSeed]
    Source: 'moulin/unaided/src/keygen/program.rs' -/
structure keygen.program.AfterSeed where
  conversion : moulin_mpc.mac.Rows
  test_bits : moulin_mpc.mac.Rows
  t : moulin_mpc.mac.Rows

/-- [moulin_unaided::keygen::Phase]
    Source: 'moulin/unaided/src/keygen.rs' -/
@[discriminant isize]
inductive keygen.Phase where
| Nonces : keygen.Phase
| Upload : keygen.Phase
| Key : keygen.Phase
| Products : keygen.Phase
| DealTest : keygen.Phase
| Program : keygen.Phase
| FinalCheck : Std.Usize → keygen.Phase
| Convert : keygen.Phase
| Seed : keygen.Phase
| SeedCommit : keygen.Phase
| SeedOpen : keygen.Phase
| Claims : keygen.Phase
| ClaimsCommit : keygen.Phase
| ClaimsOpen : keygen.Phase
| Stored : keygen.Phase

/-- [moulin_unaided::keygen::Keygen]
    Source: 'moulin/unaided/src/keygen.rs' -/
structure keygen.Keygen (E : Type) where
  channel : moulin_mpc.channel.Channel
  phase : keygen.Phase
  committee : moulin_unaided.committee.Committee
  placement : moulin_unaided.placement.Placement
  params : moulin_core.params.Params
  coins : moulin_mpc.coins.Coins
  kem_seed : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  encapsulated : deal.Encapsulated
  points : deal.Points
  wide : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)
  prep : moulin_mpc.prep.Prep E
  stages : Option keygen.program.KeygenProgram
  fourth : Option moulin_mpc.toss.Coin
  kept : Option keygen.program.Kept
  delta : alloc.vec.Vec moulin_core.field.Fp
  sums : alloc.vec.Vec moulin_core.field.Fp
  weights : alloc.vec.Vec (Array Std.I16 1280#usize)
  matrix : Option moulin_core.fips.Matrix
  after_seed : Option keygen.program.AfterSeed
  claims : alloc.vec.Vec moulin_mpc.mac.Opening
  check : moulin_mpc.check.MacCheck
  revealed : alloc.vec.Vec moulin_core.field.Fp
  listed : alloc.vec.Vec moulin_core.field.Fq
  «public» : Option moulin_unaided.share.GroupKey
  share : Option moulin_unaided.share.Share

/-- [moulin_unaided::share::Mark]
    Source: 'moulin/unaided/src/share.rs' -/
structure share.Mark where
  bytes : alloc.vec.Vec Std.U8

/-- [moulin_unaided::online::Responder]
    Source: 'moulin/unaided/src/online.rs' -/
structure online.Responder where
  cover : moulin_mpc.mac.Rows
  «public» : alloc.vec.Vec moulin_core.field.Fq
  y : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)

/-- [moulin_unaided::online::SentW]
    Source: 'moulin/unaided/src/online.rs' -/
structure online.SentW where
  w : moulin_mpc.mac.Opening
  test : moulin_mpc.mac.Rows
  cells : moulin_mpc.mac.Rows
  last : online.Responder

/-- [moulin_unaided::online::SentV]
    Source: 'moulin/unaided/src/online.rs' -/
structure online.SentV where
  w_check : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  v : moulin_mpc.mac.Opening
  cells : moulin_mpc.mac.Rows
  pick : moulin_core.pick.Pick
  last : online.Responder

/-- [moulin_unaided::online::SentCheck]
    Source: 'moulin/unaided/src/online.rs' -/
structure online.SentCheck where
  pick : moulin_core.pick.Pick
  last : online.Responder

/-- Trait declaration: [moulin_unaided::prepare::Prepare]
    Source: 'moulin/unaided/src/prepare.rs' -/
structure prepare.Prepare (Self : Type) where
  prepare_keygen : Self → committee.Committee → Result ((core.result.Result
    Unit moulin_mpc.error.Abort) × Self)
  prepare_batch : Self → committee.Committee → share.GroupKey → Slice Std.U8 →
    Std.U8 → Result ((core.result.Result Unit moulin_mpc.error.Abort) × Self)
  prepare_reshare : Self → committee.Committee → share.GroupKey → Slice Std.U8
    → Result ((core.result.Result Unit moulin_mpc.error.Abort) × Self)

/-- [moulin_unaided::reshare::Phase]
    Source: 'moulin/unaided/src/reshare.rs' -/
@[discriminant isize]
inductive reshare.Phase where
| Nonces : reshare.Phase
| Upload : reshare.Phase
| Key : reshare.Phase
| Products : reshare.Phase
| DealTest : reshare.Phase
| Program : reshare.Phase
| FinalCheck : Std.Usize → reshare.Phase
| Load : reshare.Phase
| Seed : reshare.Phase
| SeedCommit : reshare.Phase
| SeedOpen : reshare.Phase
| Sums : reshare.Phase
| SumsCommit : reshare.Phase
| SumsOpen : reshare.Phase
| Handed : reshare.Phase
| Stored : reshare.Phase

/-- [moulin_unaided::reshare::join::Join]
    Source: 'moulin/unaided/src/reshare/join.rs' -/
structure reshare.join.Join (E : Type) where
  channel : moulin_mpc.channel.Channel
  phase : reshare.Phase
  task_hash : Array Std.U8 64#usize
  old : committee.Committee
  new : committee.Committee
  «public» : moulin_unaided.share.GroupKey
  placement : moulin_unaided.placement.Placement
  coins : moulin_mpc.coins.Coins
  kem_seed : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  encapsulated : deal.Encapsulated
  fourth : moulin_mpc.toss.Tosses
  points : deal.Points
  sums : alloc.vec.Vec moulin_core.field.Fp
  weights : alloc.vec.Vec (Array Std.I16 1280#usize)
  tested : alloc.vec.Vec moulin_core.field.Fp
  share : Option moulin_unaided.share.Share
  engine : core.marker.PhantomData E

/-- [moulin_unaided::reshare::program::ReshareProgram]
    Source: 'moulin/unaided/src/reshare/program.rs' -/
structure reshare.program.ReshareProgram where
  round : Std.Usize
  sets : alloc.vec.Vec moulin_mpc.mac.Placed
  loading : load.Loading
  sum_masks : moulin_mpc.program.Wires

/-- [moulin_unaided::reshare::program::Kept]
    Source: 'moulin/unaided/src/reshare/program.rs' -/
structure reshare.program.Kept where
  conversion : moulin_mpc.mac.Rows
  seed : moulin_mpc.mac.Rows
  loaded : load.Kept

/-- [moulin_unaided::reshare::Reshare]
    Source: 'moulin/unaided/src/reshare.rs' -/
structure reshare.Reshare (E : Type) where
  channel : moulin_mpc.channel.Channel
  phase : reshare.Phase
  task_hash : Array Std.U8 64#usize
  old : committee.Committee
  new : committee.Committee
  «public» : share.GroupKey
  placement : moulin_unaided.placement.Placement
  coins : moulin_mpc.coins.Coins
  kem_seed : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  encapsulated : deal.Encapsulated
  mod_p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  wide : moulin_core.secret.Secret (alloc.vec.Vec Std.I128)
  prep : moulin_mpc.prep.Prep E
  tosses : moulin_mpc.toss.Tosses
  fourth : Option moulin_mpc.toss.Coin
  stages : Option reshare.program.ReshareProgram
  kept : Option reshare.program.Kept
  sums : alloc.vec.Vec moulin_core.field.Fp
  weights : alloc.vec.Vec (Array Std.I16 1280#usize)
  tested : alloc.vec.Vec moulin_core.field.Fp
  loaded : Option load.Kept
  conversion : Option moulin_mpc.mac.Rows
  claim : Option moulin_mpc.mac.Opening
  check : moulin_mpc.check.MacCheck

/-- [moulin_unaided::share::Consent]
    Source: 'moulin/unaided/src/share.rs' -/
structure share.Consent where
  sharing : alloc.vec.Vec Std.U8
  index : Std.U8
  target : Array Std.U8 64#usize

/-- [moulin_unaided::sign::Signing]
    Source: 'moulin/unaided/src/sign.rs' -/
structure sign.Signing where
  channel : moulin_mpc.channel.Channel
  mu : Array Std.U8 64#usize
  round : Std.U8
  opened : alloc.vec.Vec online.SentW
  picked : alloc.vec.Vec online.SentV
  checked : alloc.vec.Vec online.SentCheck
  signatures : alloc.vec.Vec (alloc.vec.Vec Std.U8)

end moulin_unaided
