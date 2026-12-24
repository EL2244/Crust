-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeLasting.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
import Rust.GlazeJoinedPool.Funs
import Rust.GlazeLastingStreams.Funs
import Rust.GlazeLastingRing.Funs
import Rust.GlazeLastingTrees.Funs
import Rust.GlazeLastingStore.Funs
import Rust.GlazeLastingMatrix.Funs
import Rust.GlazeLastingCoin.Funs
import Rust.GlazeLastingRelation.Funs
import Rust.GlazeLastingSession.Funs
import Rust.GlazeLastingPool.Funs
import Rust.GlazeLastingSign.Funs
import Rust.GlazeLastingTransfers.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::setup::shape::Shape]
    Source: 'glaze/lasting/src/setup/shape.rs' -/
structure setup.shape.Shape where
  form : params.Form
  threshold : Std.Usize
  parties : Std.Usize

/-- [glaze_lasting::setup::coordinator::Coordinator]
    Source: 'glaze/lasting/src/setup/coordinator.rs' -/
structure setup.coordinator.Coordinator (E : Type) where
  shape : setup.shape.Shape
  round : Std.Usize
  channel : moulin_mpc.channel.Channel
  prep : moulin_mpc.prep.Prep E
  gather : Option moulin_mpc.gather.Gather
  small : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)
  large : alloc.vec.Vec (alloc.vec.Vec zq.Zq)
  links : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))

/-- [glaze_lasting::setup::Request]
    Source: 'glaze/lasting/src/setup.rs' -/
structure setup.Request where
  key : Array Std.U8 64#usize
  shape : setup.shape.Shape

/-- [glaze_lasting::setup::program::Made]
    Source: 'glaze/lasting/src/setup/program.rs' -/
structure setup.program.Made where
  sk : moulin_mpc.program.Wires
  squares : alloc.vec.Vec moulin_mpc.program.Wires
  row : alloc.vec.Vec moulin_mpc.mac.Placed

/-- [glaze_lasting::setup::program::Kept]
    Source: 'glaze/lasting/src/setup/program.rs' -/
structure setup.program.Kept where
  v : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  row : moulin_mpc.mac.Rows
  handed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))

/-- [glaze_lasting::setup::rows::Own]
    Source: 'glaze/lasting/src/setup/rows.rs' -/
structure setup.rows.Own where
  y : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  rows : code.Table

/-- [glaze_lasting::setup::rows::First]
    Source: 'glaze/lasting/src/setup/rows.rs' -/
structure setup.rows.First where
  beta : code.Table
  omega : alloc.vec.Vec Std.U32

/-- [glaze_lasting::setup::rows::Second]
    Source: 'glaze/lasting/src/setup/rows.rs' -/
structure setup.rows.Second where
  chi : alloc.vec.Vec zq.Zq
  lanes : code.Table
  zero : code.Table
  masks : code.Table
  factors : alloc.vec.Vec (Array zq.Zq 2#usize)
  mac : alloc.vec.Vec moulin_core.field.F3

/-- Trait declaration: [glaze_lasting::setup::sealed::Sealed]
    Source: 'glaze/lasting/src/setup.rs' -/
structure setup.sealed.Sealed (Self : Type) where

/-- Trait declaration: [glaze_lasting::setup::Allowed]
    Source: 'glaze/lasting/src/setup.rs' -/
structure setup.Allowed (Self : Type) where
  moulin_mpcengineEngineInst : moulin_mpc.engine.Engine Self
  sealedSealedInst : setup.sealed.Sealed Self

/-- [glaze_lasting::setup::Step]
    Source: 'glaze/lasting/src/setup.rs' -/
@[discriminant isize]
inductive setup.Step where
| Send : alloc.vec.Vec Std.U8 → setup.Step
| Done : store.Store → setup.Step

/-- [glaze_lasting::setup::Run]
    Source: 'glaze/lasting/src/setup.rs' -/
structure setup.Run (E : Type) where
  request : setup.Request
  round : Std.Usize
  channel : moulin_mpc.channel.Channel
  pairs : glaze_lasting.pairs.Pairs
  own_key : zeroize.Zeroizing (Array Std.U8 32#usize)
  coins : moulin_mpc.coins.Coins
  later : moulin_core.secret.Secret (Array Std.U8 64#usize)
  draws : Option glaze_lasting.draws.Draws
  prep : moulin_mpc.prep.Prep E
  tosses : moulin_mpc.toss.Tosses
  commitments : alloc.vec.Vec Std.U8
  made : Option setup.program.Made
  kept : Option setup.program.Kept
  row : Option moulin_mpc.mac.Rows
  rest : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  w : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  share : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  tied : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  own : Option setup.rows.Own
  ends : alloc.vec.Vec setup.transfers.Pair
  proving : alloc.vec.Vec (Option columns.Prover)
  holding : alloc.vec.Vec (Option columns.Verifier)
  provers : alloc.vec.Vec columns.Prover
  verifiers : alloc.vec.Vec columns.Verifier
  first : Option setup.rows.First
  lanes : alloc.vec.Vec Std.I64
  second : Option setup.rows.Second
  mac : moulin_mpc.check.MacCheck

/-- [glaze_lasting::setup::Party]
    Source: 'glaze/lasting/src/setup.rs' -/
structure setup.Party (E : Type) where
  run : Option (setup.Run E)

end glaze_lasting
