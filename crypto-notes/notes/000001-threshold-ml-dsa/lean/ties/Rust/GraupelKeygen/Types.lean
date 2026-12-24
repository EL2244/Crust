-- Written by code/translate.sh from the crate graupel-keygen. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.GraupelFhe.Funs
import Rust.Graupel.Funs
import Rust.GraupelReshare.Funs
import Rust.MoulinUnaided.Funs
import Rust.GraupelKeygen.Models.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace graupel_keygen

/-- [graupel_fhe::adjoint::Weights]
    Source: 'graupel/fhe/src/adjoint.rs' -/
structure graupel_fhe.adjoint.Weights where
  main : alloc.vec.Vec Std.U64
  square : alloc.vec.Vec Std.U64
  opening : alloc.vec.Vec Std.U64
  lock_keys : alloc.vec.Vec Std.U64
  lock_products : alloc.vec.Vec Std.U64
  signing : alloc.vec.Vec Std.U64
  gamma : alloc.vec.Vec Std.U64
  constant : Std.U64

/-- [graupel_fhe::table::RowKind]
    Source: 'graupel/fhe/src/table.rs' -/
@[discriminant isize]
inductive graupel_fhe.table.RowKind where
| SigningKey : graupel_fhe.table.RowKind
| Zero : graupel_fhe.table.RowKind
| Lock : graupel_fhe.table.RowKind
| Relinearize : graupel_fhe.table.RowKind
| ToOpening : graupel_fhe.table.RowKind
| Rotate16 : graupel_fhe.table.RowKind
| Frobenius : graupel_fhe.table.RowKind
| InvertZeta5 : graupel_fhe.table.RowKind
| RotateSource : graupel_fhe.table.RowKind
| Zeta11Source : graupel_fhe.table.RowKind
| InvertSource : graupel_fhe.table.RowKind
| Seed : graupel_fhe.table.RowKind
| ConjugateKey : graupel_fhe.table.RowKind
| Gamma : graupel_fhe.table.RowKind

/-- [graupel_fhe::table::Row]
    Source: 'graupel/fhe/src/table.rs' -/
structure graupel_fhe.table.Row where
  kind : graupel_fhe.table.RowKind
  number : Std.Usize
  primes : alloc.vec.Vec Std.U64
  count : Std.Usize

/-- [graupel_keygen::upload::Claim]
    Source: 'graupel/keygen/src/upload.rs' -/
structure upload.Claim where
  prime : Std.U64
  digits : Std.Usize
  on_shares : Bool

/-- [graupel_keygen::claims::Public]
    Source: 'graupel/keygen/src/claims.rs' -/
structure claims.Public where
  sid : Array Std.U8 64#usize
  omega : alloc.vec.Vec moulin_core.field.Fp
  rho : Array Std.U8 32#usize
  table : alloc.vec.Vec Std.U8
  t : alloc.vec.Vec Std.U32
  projected : alloc.vec.Vec Std.I128

/-- [graupel_keygen::claims::Tables]
    Source: 'graupel/keygen/src/claims.rs' -/
structure claims.Tables where
  all : alloc.vec.Vec upload.Claim
  starts : alloc.vec.Vec Std.Usize
  rows : alloc.vec.Vec graupel_fhe.table.Row
  groups : alloc.vec.Vec (Array Std.Usize 2#usize)
  adjoint : graupel_fhe.adjoint.Adjoint
  columns : alloc.vec.Vec (Array (Array Std.U32 256#usize) 6#usize)

/-- [graupel_keygen::projection::Projection]
    Source: 'graupel/keygen/src/projection.rs' -/
structure projection.Projection where
  rows : alloc.vec.Vec Std.U8
  columns : alloc.vec.Vec Std.U8

/-- [graupel_keygen::coordinator::Replies]
    Source: 'graupel/keygen/src/coordinator.rs' -/
structure coordinator.Replies where
  common : alloc.vec.Vec Std.U8
  «private» : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  last : Bool

/-- [graupel_keygen::coordinator::Late]
    Source: 'graupel/keygen/src/coordinator.rs' -/
structure coordinator.Late where
  round : Std.Usize
  uploads : Option moulin_mpc.gather.Gather
  all : moulin_mpc.gather.Gather
  points : alloc.vec.Vec (alloc.vec.Vec Std.U8)
  taken : alloc.vec.Vec Bool

/-- [graupel_keygen::error::Abort]
    Source: 'graupel/keygen/src/error.rs' -/
@[discriminant isize]
inductive error.Abort where
| Committee : error.Abort
| Engine : moulin_mpc.error.Abort → error.Abort
| KeyRefused : error.Abort
| Table : graupel.Abort → error.Abort
| OwnWidth : error.Abort
| LongErrors : error.Abort
| LongMasks : error.Abort
| FarGamma : error.Abort
| FalseClaim : error.Abort
| FalseShares : error.Abort

/-- [graupel_keygen::slots::Maps]
    Source: 'graupel/keygen/src/slots.rs' -/
structure slots.Maps where
  to_points : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)
  from_points : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)
  to_parts : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)
  from_parts : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)

/-- [graupel_keygen::program::Tests]
    Source: 'graupel/keygen/src/program.rs' -/
structure program.Tests where
  candidates : alloc.vec.Vec moulin_mpc.program.Wires
  pairs : alloc.vec.Vec moulin_mpc.program.Wires
  ranges : moulin_mpc.gadgets.Comparisons
  in_range : moulin_mpc.program.Opened
  chosen : Array Std.Usize 2#usize
  masked : moulin_mpc.program.Opened
  ends : moulin_mpc.gadgets.Comparisons

/-- [graupel_keygen::program::Thinning]
    Source: 'graupel/keygen/src/program.rs' -/
structure program.Thinning where
  sources : moulin_mpc.program.Wires
  masks : moulin_mpc.program.Wires
  inverses : moulin_mpc.program.Stored

/-- [graupel_keygen::program::Secrets]
    Source: 'graupel/keygen/src/program.rs' -/
structure program.Secrets where
  round : Std.Usize
  sets : alloc.vec.Vec moulin_mpc.mac.Placed
  maps : slots.Maps
  squares : moulin_mpc.gadgets.Masks
  products : Array moulin_mpc.program.Wires 2#usize
  thinning : Array program.Thinning 3#usize
  trit_twins : Array moulin_mpc.program.Wires 2#usize
  trits : moulin_mpc.gadgets.Trits
  sk : moulin_mpc.program.Wires
  ok : moulin_mpc.program.Wires
  g : moulin_mpc.program.Wires
  lock_products : alloc.vec.Vec moulin_mpc.program.Wires
  square_points : moulin_mpc.program.Wires
  correlation : moulin_mpc.program.Wires
  a : moulin_mpc.program.Wires
  a_squares : moulin_mpc.program.Wires
  norm_squares : moulin_mpc.program.Wires
  tests : program.Tests

/-- [graupel_keygen::placement::Placement]
    Source: 'graupel/keygen/src/placement.rs' -/
structure placement.Placement where
  layout : moulin_mpc.layout.Layout
  sets : alloc.vec.Vec moulin_mpc.mac.Placed
  twins : alloc.vec.Vec (Array Std.U32 2#usize)
  free : alloc.vec.Vec Std.U32
  twin_starts : alloc.vec.Vec Std.Usize
  free_starts : alloc.vec.Vec Std.Usize

/-- [graupel_keygen::early::Phase]
    Source: 'graupel/keygen/src/early.rs' -/
@[discriminant isize]
inductive early.Phase where
| Nonces : early.Phase
| Upload : early.Phase
| Key : early.Phase
| Products : early.Phase
| Program : early.Phase
| FinalCheck : Std.Usize → early.Phase

/-- [graupel_keygen::draws::Masks]
    Source: 'graupel/keygen/src/draws.rs' -/
structure draws.Masks where
  secrets : zeroize.Zeroizing (alloc.vec.Vec Std.I128)
  gamma_noise : zeroize.Zeroizing (alloc.vec.Vec Std.I128)
  projections : zeroize.Zeroizing (alloc.vec.Vec Std.I128)
  m2 : zeroize.Zeroizing (alloc.vec.Vec Std.I128)
  m3 : zeroize.Zeroizing (alloc.vec.Vec Std.I128)
  digits : zeroize.Zeroizing (alloc.vec.Vec Std.I128)

/-- [graupel_keygen::early::Early]
    Source: 'graupel/keygen/src/early.rs' -/
structure early.Early (E : Type) where
  channel : moulin_mpc.channel.Channel
  phase : early.Phase
  committee : graupel_reshare.Committee
  placement : graupel_keygen.placement.Placement
  coins : moulin_mpc.coins.Coins
  kem_seed : zeroize.Zeroizing (Array Std.U8 64#usize)
  capsules : alloc.vec.Vec Std.U8
  secrets : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)
  prep : moulin_mpc.prep.Prep E
  program : Option graupel_keygen.program.Secrets
  rows : Option (moulin_mpc.mac.Rows × moulin_mpc.mac.Rows)
  masks : Option draws.Masks

/-- [graupel_keygen::coordinator::Coordinator]
    Source: 'graupel/keygen/src/coordinator.rs' -/
structure coordinator.Coordinator (E : Type) where
  threshold : Std.Usize
  parties : Std.Usize
  early : Option (moulin_mpc.session.Coordinator (graupel_keygen.early.Early E))
  late : Option coordinator.Late

/-- [graupel_keygen::early::Checked]
    Source: 'graupel/keygen/src/early.rs' -/
structure early.Checked where
  channel : moulin_mpc.channel.Channel
  coins : moulin_mpc.coins.Coins
  rows : (moulin_mpc.mac.Rows × moulin_mpc.mac.Rows)
  masks : Option draws.Masks

/-- Trait declaration: [graupel_keygen::draws::Streams]
    Source: 'graupel/keygen/src/draws.rs' -/
structure draws.Streams (Self : Type) where
  stream : Self → Slice Std.U8 → Std.U16 → Result (core.result.Result
    moulin_core.hash.Stream moulin_mpc.error.Abort)

/-- [graupel_keygen::placement::Taken]
    Source: 'graupel/keygen/src/placement.rs' -/
@[reducible]
def _root_.graupel_keygen.placement.Taken := alloc.vec.Vec Bool

/-- [graupel_keygen::placement::Square]
    Source: 'graupel/keygen/src/placement.rs' -/
@[discriminant isize]
inductive placement.Square where
| Unasked : placement.Square
| Held : placement.Square
| Opened : placement.Square

/-- [graupel_keygen::placement::Region]
    Source: 'graupel/keygen/src/placement.rs' -/
structure placement.Region where
  count : Std.Usize
  square : placement.Square

/-- [graupel_keygen::placement::Set]
    Source: 'graupel/keygen/src/placement.rs' -/
structure placement.Set where
  rows : Std.Usize
  masks : Std.Usize

/-- [graupel_keygen::placement::Needs]
    Source: 'graupel/keygen/src/placement.rs' -/
structure placement.Needs where
  masks : Std.Usize
  sets : alloc.vec.Vec placement.Set
  twins : alloc.vec.Vec placement.Region
  free : alloc.vec.Vec placement.Region
  tosses : Std.Usize

/-- [graupel_keygen::late::Stored]
    Source: 'graupel/keygen/src/late.rs' -/
structure late.Stored where
  table : alloc.vec.Vec Std.U8
  share : graupel.key.KeyShare
  tags : graupel_reshare.NewStored
  t0 : alloc.vec.Vec Std.U8

/-- [graupel_keygen::late::Step]
    Source: 'graupel/keygen/src/late.rs' -/
@[discriminant isize]
inductive late.Step where
| Send : alloc.vec.Vec Std.U8 → late.Step
| Listen : late.Step
| Store : late.Stored → late.Step

/-- [graupel_keygen::late::Admitted]
    Source: 'graupel/keygen/src/late.rs' -/
structure late.Admitted where
  table : alloc.vec.Vec Std.U8
  share : graupel.key.KeyShare
  tags : graupel_reshare.NewStored
  t0 : alloc.vec.Vec Std.U8

/-- [graupel_keygen::late::ErrorKey]
    Source: 'graupel/keygen/src/late.rs' -/
@[reducible]
def _root_.graupel_keygen.late.ErrorKey := moulin_core.secret.Secret (alloc.vec.Vec Std.U8)

/-- [graupel_keygen::late::Own]
    Source: 'graupel/keygen/src/late.rs' -/
structure late.Own where
  secrets : zeroize.Zeroizing (alloc.vec.Vec Std.I64)
  bare : zeroize.Zeroizing (alloc.vec.Vec Std.I64)
  errors : zeroize.Zeroizing (alloc.vec.Vec Std.I16)

/-- [graupel_keygen::late::Late]
    Source: 'graupel/keygen/src/late.rs' -/
structure late.Late where
  channel : moulin_mpc.channel.Channel
  coins : moulin_mpc.coins.Coins
  committee : graupel_reshare.Committee
  lasting : zeroize.Zeroizing (Array Std.U8 64#usize)
  trial : Option Std.U64
  round : Std.Usize
  rows : Option (moulin_mpc.mac.Rows × moulin_mpc.mac.Rows)
  own : Option late.Own
  opened : alloc.vec.Vec Std.I64
  shift : alloc.vec.Vec moulin_core.field.Fp
  forms : alloc.vec.Vec moulin_core.field.Fp
  «public» : claims.Public
  table_hash : Array Std.U8 64#usize
  points : zeroize.Zeroizing (alloc.vec.Vec Std.U32)
  projection : Option graupel_keygen.projection.Projection
  totals : alloc.vec.Vec Std.U64
  check : moulin_mpc.check.MacCheck

/-- [graupel_keygen::party::Identity]
    Source: 'graupel/keygen/src/party.rs' -/
structure party.Identity where
  kem_seed : zeroize.Zeroizing (Array Std.U8 64#usize)
  lasting : zeroize.Zeroizing (Array Std.U8 64#usize)

/-- [graupel_keygen::party::Party]
    Source: 'graupel/keygen/src/party.rs' -/
structure party.Party (E : Type) where
  committee : graupel_reshare.Committee
  lasting : zeroize.Zeroizing (Array Std.U8 64#usize)
  trial : Option Std.U64
  early : Option (moulin_mpc.session.Party (graupel_keygen.early.Early E))
  late : Option graupel_keygen.late.Late

end graupel_keygen
