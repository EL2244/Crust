-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeLevers.Funs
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
import Rust.GlazeSamplesRounds.Funs
import Rust.GlazeLeversLayout.Funs
import Rust.GlazeLeversCoin.Funs
import Rust.GlazeLeversSession.Funs
import Rust.GlazeLeversPool.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::sign::Asked]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Asked where
  k : Std.Usize
  group : Std.Usize
  sum : alloc.vec.Vec Std.U8
  path : alloc.vec.Vec (Array Std.U8 64#usize)
  seeds : alloc.vec.Vec Std.U8
  scores : alloc.vec.Vec glaze_proof.field.Fp

/-- [glaze_lasting_levers::sign::Scored]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Scored where
  c_tilde : alloc.vec.Vec (Array Std.U8 64#usize)
  live : alloc.vec.Vec Bool
  scores : zeroize.Zeroizing (alloc.vec.Vec glaze_proof.field.Fp)

/-- [glaze_lasting_levers::sign::Bound]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Bound where
  digest : Array Std.U8 64#usize
  content : Array Std.U8 64#usize
  mu : Array Std.U8 64#usize

/-- [glaze_lasting_levers::sign::Drawn]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Drawn where
  y : alloc.vec.Vec (Array Std.I64 256#usize)
  latent : glaze.latent.Latent
  radius : Std.I64
  fixed : glaze.latent.Fixed

/-- [glaze_lasting_levers::sign::Committed]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Committed where
  drawn : alloc.vec.Vec sign.Drawn
  seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [glaze_lasting_levers::sign::steps::Taken]
    Source: 'glaze/lasting-levers/src/sign/steps.rs' -/
structure sign.steps.Taken where
  committed : sign.Committed
  bound : sign.Bound
  scored : sign.Scored
  asked : sign.Asked
  seed : zeroize.Zeroizing (alloc.vec.Vec Std.U8)

/-- [glaze_lasting_levers::sign::View]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.View where
  digest : Array Std.U8 64#usize
  links : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)

/-- [glaze_lasting_levers::sign::Called]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Called where
  y : zeroize.Zeroizing (alloc.vec.Vec (Array Std.I64 256#usize))
  content : Array Std.U8 64#usize
  attempt : Std.Usize
  group : Std.Usize
  c_tilde : Array Std.U8 64#usize
  scores : alloc.vec.Vec glaze_proof.field.Fp
  link : Array glaze_proof.field.Fp 4#usize
  first : Array Std.U8 64#usize
  lanes : claims.Lanes

/-- [glaze_lasting_levers::sign::Weighed]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Weighed where
  called : sign.Called
  view : sign.View

/-- [glaze_lasting_levers::sign::Waiting]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
@[discriminant isize]
inductive sign.Waiting where
| Multiply : sign.Waiting
| Answer : sign.Weighed → check.Tested → sign.Waiting

/-- [glaze_lasting_levers::sign::Block]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
@[discriminant isize]
inductive sign.Block where
| Fresh : sign.Block
| Committed : sign.Committed → sign.Block
| Bound : sign.Committed → sign.Bound → sign.Block
| Scored : sign.Committed → sign.Bound → sign.Scored → sign.Block
| Proved : sign.Called → sign.Block
| Weighed : sign.Weighed → check.Call → sign.Block
| Spent : sign.Block

/-- [glaze_lasting_levers::sign::Pool]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Pool where
  run : pool.Run
  state : alloc.vec.Vec sign.Block
  called : alloc.vec.Vec Bool
  waiting : Option sign.Waiting

/-- [glaze_lasting_levers::sign::steps::{glaze_lasting_levers::sign::Pool}::called::{closure}]
    Source: 'glaze/lasting-levers/src/sign/steps.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.sign.steps.Pool.called.closure := Array Std.U8 64#usize

/-- [glaze_lasting_levers::sign::steps::{glaze_lasting_levers::sign::Pool}::proof::{closure}]
    Source: 'glaze/lasting-levers/src/sign/steps.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.sign.steps.Pool.proof.closure := Unit

/-- [glaze_lasting_levers::sign::Step]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
@[discriminant isize]
inductive sign.Step where
| Send : alloc.vec.Vec Std.U8 → sign.Step
| Write : glaze_lasting_samples.store.Write → sign.Step
| Ready : sign.Step

/-- [glaze_lasting_levers::sign::Signer]
    Source: 'glaze/lasting-levers/src/sign.rs' -/
structure sign.Signer where
  group : alloc.sync.Arc glaze_joined.keys.Group
  key : glaze_joined.keys.Key
  pool : Option sign.Pool
  last : Option (Array Std.U8 64#usize)

end glaze_lasting_levers
