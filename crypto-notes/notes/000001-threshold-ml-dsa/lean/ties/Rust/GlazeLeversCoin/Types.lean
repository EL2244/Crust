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
import Rust.GlazeLeversLayout.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::claims::Lane]
    Source: 'glaze/lasting-levers/src/claims.rs' -/
structure claims.Lane where
  forms : alloc.vec.Vec (alloc.vec.Vec (Std.Usize × moulin_core.field.Fp))
  place : alloc.vec.Vec Std.Usize
  linear : alloc.vec.Vec moulin_core.field.Fp
  constant : moulin_core.field.Fp

/-- [glaze_lasting_levers::claims::Lanes]
    Source: 'glaze/lasting-levers/src/claims.rs' -/
structure claims.Lanes where
  coin : Std.Usize
  group : Std.Usize
  differences : alloc.vec.Vec (alloc.vec.Vec (Std.Usize ×
    moulin_core.field.Fp))
  lanes : alloc.vec.Vec claims.Lane

/-- [glaze_lasting_levers::program::Record]
    Source: 'glaze/lasting-levers/src/program.rs' -/
structure program.Record where
  squares : alloc.vec.Vec moulin_core.field.Fp
  opened : alloc.vec.Vec moulin_core.field.Fp

/-- [glaze_lasting_levers::program::Tape]
    Source: 'glaze/lasting-levers/src/program.rs' -/
structure program.Tape where
  chain : Std.Usize
  sources : Std.Usize
  masks : Std.Usize
  crosses : alloc.vec.Vec (Array Std.Usize 3#usize)
  rounds : alloc.vec.Vec (alloc.vec.Vec program.Times)
  «end» : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)

/-- [glaze_lasting_levers::program::Program]
    Source: 'glaze/lasting-levers/src/program.rs' -/
structure program.Program where
  tape : program.Tape
  coins : Std.Usize
  cells : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  round : Std.Usize
  used : Std.Usize
  record : program.Record

end glaze_lasting_levers
