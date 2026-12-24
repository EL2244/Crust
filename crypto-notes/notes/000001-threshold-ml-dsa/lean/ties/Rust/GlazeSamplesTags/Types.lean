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
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::samples::Toward]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
structure samples.Toward where
  long : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  joined : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)

/-- [glaze_lasting_samples::samples::On]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
structure samples.On where
  digits : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  long : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  joined : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)

/-- [glaze_lasting_samples::samples::Sent]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
structure samples.Sent where
  samples : moulin_core.secret.Secret (alloc.vec.Vec
    moulin_mpc.ring.int192.I192)
  rests : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)

/-- [glaze_lasting_samples::samples::commit::{closure}]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.samples.commit.closure (M : Type) := Slice M

/-- [glaze_lasting_samples::samples::Table]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
structure samples.Table (M : Type) where
  count : Std.Usize
  data : moulin_core.secret.Secret (alloc.vec.Vec M)

/-- [glaze_lasting_samples::samples::Counters]
    Source: 'glaze/lasting-samples/src/samples.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.samples.Counters := alloc.vec.Vec Std.U8

end glaze_lasting_samples
