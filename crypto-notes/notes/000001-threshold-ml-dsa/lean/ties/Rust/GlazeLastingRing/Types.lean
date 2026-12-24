-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeLasting.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
import Rust.GlazeJoinedPool.Funs
import Rust.GlazeLastingStreams.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::code::Table]
    Source: 'glaze/lasting/src/code.rs' -/
structure code.Table where
  rows : Std.Usize
  data : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)

/-- [glaze_lasting::code::Grouped]
    Source: 'glaze/lasting/src/code.rs' -/
structure code.Grouped where
  rows : Std.Usize
  groups : Std.Usize
  data : alloc.vec.Vec zq.four.Four

/-- [glaze_lasting::ring::Vectors]
    Source: 'glaze/lasting/src/ring.rs' -/
structure ring.Vectors where
  samples : Std.Usize
  rank : Std.Usize
  hat : alloc.vec.Vec zq.four.Four

end glaze_lasting
