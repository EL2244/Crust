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
import Rust.GlazeLasting.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::store::Store]
    Source: 'glaze/lasting/src/store.rs' -/
structure store.Store where
  form : params.Form
  key : Array Std.U8 64#usize
  party : Std.Usize
  threshold : Std.Usize
  «name» : Array Std.U8 64#usize
  sid : Array Std.U8 64#usize
  share : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  provers : alloc.vec.Vec columns.Prover
  verifiers : alloc.vec.Vec columns.Verifier
  own : zeroize.Zeroizing (Array Std.U8 32#usize)

/-- [glaze_lasting::store::Loaded]
    Source: 'glaze/lasting/src/store.rs' -/
structure store.Loaded where
  store : glaze_lasting.store.Store
  hat : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  rows : code.Table
  marks : Std.U32
  owed : Bool
  keys : zeroize.Zeroizing (Array Std.U8 32#usize)
  load : ext.Load

/-- [glaze_lasting::store::Write]
    Source: 'glaze/lasting/src/store.rs' -/
def _root_.glaze_lasting.store.Write := alloc.vec.Vec Std.U8 × ext.Load

end glaze_lasting
