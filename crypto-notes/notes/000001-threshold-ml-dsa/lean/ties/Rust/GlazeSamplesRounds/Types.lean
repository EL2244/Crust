-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeSamples.Funs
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
import Rust.GlazeLastingSetup.Funs
import Rust.GlazeSamplesTags.Funs
import Rust.GlazeSamplesInner.Funs
import Rust.GlazeSamplesStore.Funs
import Rust.GlazeSamplesSetup.Funs
import Rust.GlazeSamplesScore.Funs
import Rust.GlazeSamplesRelation.Funs
import Rust.GlazeSamplesMember.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::coordinator::Coordinator]
    Source: 'glaze/lasting-samples/src/setup/coordinator.rs' -/
structure setup.coordinator.Coordinator (E : Type) where
  shape : setup.shape.Shape
  round : Std.Usize
  channel : moulin_mpc.channel.Channel
  prep : moulin_mpc.prep.Prep E
  gather : Option moulin_mpc.gather.Gather
  small : alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp)
  large : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)
  links : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8))

/-- [glaze_lasting_samples::setup::Request]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
structure setup.Request where
  key : Array Std.U8 64#usize
  shape : setup.shape.Shape

/-- Trait declaration: [glaze_lasting_samples::setup::sealed::Sealed]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
structure setup.sealed.Sealed (Self : Type) where

/-- Trait declaration: [glaze_lasting_samples::setup::Allowed]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
structure setup.Allowed (Self : Type) where
  moulin_mpcengineEngineInst : moulin_mpc.engine.Engine Self
  sealedSealedInst : setup.sealed.Sealed Self

/-- [glaze_lasting_samples::setup::Step]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[discriminant isize]
inductive setup.Step where
| Send : alloc.vec.Vec Std.U8 → setup.Step
| Done : store.Store → setup.Step

/-- [glaze_lasting_samples::setup::Run]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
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
  share : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  own : Option setup.keys.Own
  listed : alloc.vec.Vec Std.U8
  ends : alloc.vec.Vec glaze_lasting.setup.transfers.Pair
  proving : alloc.vec.Vec (Option setup.keys.Side)
  holding : alloc.vec.Vec (Option setup.keys.Held)
  provers : alloc.vec.Vec samples.Toward
  verifiers : alloc.vec.Vec samples.On
  first : Option setup.tie.First
  lanes : alloc.vec.Vec Std.I64
  second : Option setup.tie.Second
  mac : moulin_mpc.check.MacCheck

/-- [glaze_lasting_samples::setup::Party]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
structure setup.Party (E : Type) where
  run : Option (setup.Run E)

end glaze_lasting_samples
