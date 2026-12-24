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
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::relation::weigh::Maps]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.relation.weigh.Maps := moulin_core.secret.Secret (alloc.vec.Vec field.K)

/-- [glaze_lasting_samples::relation::weigh::Weights]
    Source: 'glaze/lasting-samples/src/relation/weigh.rs' -/
structure relation.weigh.Weights where
  ranges : alloc.vec.Vec relation.values.Range
  limbs : alloc.vec.Vec field.K
  rules : alloc.vec.Vec field.K
  turned : alloc.vec.Vec field.K
  tables : Array (Array field.K 32#usize) 2#usize
  constant : field.K

/-- [glaze_lasting_samples::relation::Kept]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Kept where
  sent : samples.Sent
  g : alloc.vec.Vec Std.I16
  z : alloc.vec.Vec Std.I64

/-- [glaze_lasting_samples::relation::Begun]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Begun where
  vectors : inner.Vectors
  held : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  first : samples.Sent
  salt : zeroize.Zeroizing (Array Std.U8 32#usize)
  of_call : glaze_lasting.draws.Draws
  d : glaze.draw.Draw
  opened : mldsa.keccak.Xof

/-- [glaze_lasting_samples::relation::Listed]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Listed where
  prover : Std.Usize
  vectors : inner.Vectors
  of_call : glaze_lasting.draws.Draws
  weights : relation.weigh.Weights
  pd : Array Std.U8 64#usize
  context : Array Std.U8 64#usize
  values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  rests : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  held : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  w : moulin_core.secret.Secret (alloc.vec.Vec field.K)
  images : relation.weigh.Maps

/-- [glaze_lasting_samples::relation::Read]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Read where
  leaf : Array Std.U8 64#usize
  context : Array Std.U8 64#usize
  st : relation.Statement
  places : relation.Places
  pd : Array Std.U8 64#usize
  weights : relation.weigh.Weights
  samples : alloc.vec.Vec moulin_mpc.ring.int192.I192
  counters : glaze_lasting_samples.samples.Counters
  opened : alloc.vec.Vec moulin_core.field.Fp
  handed : alloc.vec.Vec Std.U8

end glaze_lasting_samples
