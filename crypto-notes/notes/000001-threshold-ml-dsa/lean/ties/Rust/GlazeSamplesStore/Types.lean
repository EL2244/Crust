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
import Rust.GlazeLasting.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::store::Store]
    Source: 'glaze/lasting-samples/src/store.rs' -/
structure store.Store where
  form : params.Form
  key : Array Std.U8 64#usize
  party : Std.Usize
  threshold : Std.Usize
  «name» : Array Std.U8 64#usize
  sid : Array Std.U8 64#usize
  share : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  own : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  provers : alloc.vec.Vec samples.Toward
  verifiers : alloc.vec.Vec samples.On
  own_key : zeroize.Zeroizing (Array Std.U8 32#usize)

/-- [glaze_lasting_samples::store::Loaded]
    Source: 'glaze/lasting-samples/src/store.rs' -/
structure store.Loaded where
  store : glaze_lasting_samples.store.Store
  hat : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  marks : Std.U32
  owed : Bool
  keys : zeroize.Zeroizing (Array Std.U8 32#usize)
  load : glaze_lasting.ext.Load

/-- [glaze_lasting_samples::store::Write]
    Source: 'glaze/lasting-samples/src/store.rs' -/
def _root_.glaze_lasting_samples.store.Write := alloc.vec.Vec Std.U8 × glaze_lasting.ext.Load

end glaze_lasting_samples
