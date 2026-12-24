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
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::chain::Chain]
    Source: 'glaze/lasting-levers/src/chain.rs' -/
structure chain.Chain where
  steps : alloc.vec.Vec Std.Usize
  blocks : Std.Usize
  «end» : Std.Usize
  round : Std.Usize

/-- [glaze_lasting_levers::layout::Layout]
    Source: 'glaze/lasting-levers/src/layout.rs' -/
structure layout.Layout where
  per_block : Std.Usize
  blocks : Std.Usize
  groups : Std.Usize
  chain : Std.Usize
  index : Std.Usize
  tree : Bool
  «class» : class.Class
  asked : alloc.vec.Vec Std.Usize
  masks : Std.Usize
  slots : alloc.vec.Vec Std.Usize
  samples : Std.Usize
  crosses : alloc.vec.Vec Std.Usize
  last : Std.Usize

/-- [glaze_lasting_levers::session::Plan]
    Source: 'glaze/lasting-levers/src/session.rs' -/
structure session.Plan where
  «class» : class.Class
  samples : Std.Usize
  products : alloc.vec.Vec (Array Std.Usize 2#usize)
  last : Std.Usize
  groups : Std.Usize

end glaze_lasting_levers
