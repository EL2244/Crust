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

/-- [glaze_lasting::layout::Layout]
    Source: 'glaze/lasting/src/layout.rs' -/
structure layout.Layout where
  per_block : Std.Usize
  blocks : Std.Usize
  groups : Std.Usize
  chain : Std.Usize
  index : Std.Usize
  tree : Bool
  asked : alloc.vec.Vec Std.Usize
  masks : Std.Usize

/-- [glaze_lasting::claims::Lane]
    Source: 'glaze/lasting/src/claims.rs' -/
structure claims.Lane where
  scale : alloc.vec.Vec moulin_core.field.Fp
  place : alloc.vec.Vec Std.Usize
  linear : alloc.vec.Vec moulin_core.field.Fp
  constant : moulin_core.field.Fp

/-- [glaze_lasting::claims::Lanes]
    Source: 'glaze/lasting/src/claims.rs' -/
structure claims.Lanes where
  coin : Std.Usize
  group : Std.Usize
  first : Std.Usize
  spare : Array Std.Usize 5#usize
  lanes : alloc.vec.Vec claims.Lane

/-- [glaze_lasting::program::Record]
    Source: 'glaze/lasting/src/program.rs' -/
structure program.Record where
  squares : alloc.vec.Vec moulin_core.field.Fp
  opened : alloc.vec.Vec moulin_core.field.Fp
  spare : alloc.vec.Vec moulin_core.field.Fp

/-- [glaze_lasting::program::Times]
    Source: 'glaze/lasting/src/program.rs' -/
structure program.Times where
  sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)
  squares : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)
  target : Std.Usize

/-- [glaze_lasting::program::Tape]
    Source: 'glaze/lasting/src/program.rs' -/
structure program.Tape where
  chain : Std.Usize
  sources : Std.Usize
  masks : Std.Usize
  rounds : alloc.vec.Vec (alloc.vec.Vec program.Times)
  «end» : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)

/-- [glaze_lasting::program::Program]
    Source: 'glaze/lasting/src/program.rs' -/
structure program.Program where
  tape : program.Tape
  coins : Std.Usize
  width : Std.Usize
  cells : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  spare : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  round : Std.Usize
  used : Std.Usize
  record : program.Record

end glaze_lasting
