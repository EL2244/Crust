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
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::keys::Own]
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
structure setup.keys.Own where
  secret : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  masks : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  values : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  rests : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  vectors : inner.Vectors

/-- [glaze_lasting_samples::setup::keys::Side]
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
structure setup.keys.Side where
  trees : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  masks : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  long : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  table : samples.Table glaze_lasting.zq.Zq

/-- [glaze_lasting_samples::setup::keys::Held]
    Source: 'glaze/lasting-samples/src/setup/keys.rs' -/
structure setup.keys.Held where
  missing : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  digits : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  keys : setup.keys.Side

/-- [glaze_lasting_samples::setup::leaves::Sums]
    Source: 'glaze/lasting-samples/src/setup/leaves.rs' -/
structure setup.leaves.Sums where
  long : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)
  masks : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)

/-- [glaze_lasting_samples::setup::program::Made]
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
structure setup.program.Made where
  sk : moulin_mpc.program.Wires
  squares : alloc.vec.Vec moulin_mpc.program.Wires
  row : alloc.vec.Vec moulin_mpc.mac.Placed

/-- [glaze_lasting_samples::setup::program::Kept]
    Source: 'glaze/lasting-samples/src/setup/program.rs' -/
structure setup.program.Kept where
  v : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  row : moulin_mpc.mac.Rows
  handed : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp))

/-- [glaze_lasting_samples::setup::shape::Shape]
    Source: 'glaze/lasting-samples/src/setup/shape.rs' -/
structure setup.shape.Shape where
  form : params.Form
  threshold : Std.Usize
  parties : Std.Usize

/-- [glaze_lasting_samples::setup::tie::First]
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
structure setup.tie.First where
  chi : alloc.vec.Vec Std.I32
  lanes : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)
  omega : alloc.vec.Vec Std.U32

/-- [glaze_lasting_samples::setup::tie::Opened]
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
structure setup.tie.Opened where
  own : alloc.vec.Vec moulin_mpc.ring.int192.I192
  columns : alloc.vec.Vec glaze_lasting.zq.Zq

/-- [glaze_lasting_samples::setup::tie::Second]
    Source: 'glaze/lasting-samples/src/setup/tie.rs' -/
structure setup.tie.Second where
  chi : alloc.vec.Vec glaze_lasting.zq.Zq
  joined : alloc.vec.Vec glaze_lasting.zq.Zq
  zero : alloc.vec.Vec glaze_lasting.zq.Zq
  factors : alloc.vec.Vec (Array glaze_lasting.zq.Zq 2#usize)
  mac : alloc.vec.Vec moulin_core.field.F3

end glaze_lasting_samples
