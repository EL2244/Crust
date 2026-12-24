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
import Rust.GlazeLastingStore.Funs
import Rust.GlazeLastingMatrix.Funs
import Rust.GlazeLastingRelation.Funs
import Rust.GlazeLasting.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::check::Call]
    Source: 'glaze/lasting/src/check.rs' -/
structure check.Call where
  group : Std.Usize
  context : Array Std.U8 64#usize
  lasting : alloc.vec.Vec code.Grouped
  fresh : alloc.vec.Vec code.Table
  first : Std.Usize
  own : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  «class» : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)

/-- [glaze_lasting::check::Tested]
    Source: 'glaze/lasting/src/check.rs' -/
structure check.Tested where
  sums : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  «class» : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  failed : moulin_core.secret.Secret (Array Std.U64 1#usize)

/-- [glaze_lasting::session::Early]
    Source: 'glaze/lasting/src/session.rs' -/
structure session.Early where
  chi : alloc.vec.Vec zq.Zq
  back : alloc.vec.Vec zq.Zq
  lasting : Array code.Grouped 1#usize
  fresh : code.Table

/-- [glaze_lasting::session::Session]
    Source: 'glaze/lasting/src/session.rs' -/
structure session.Session where
  pairs : glaze_lasting.pairs.Pairs
  plan : session.Plan
  store : Array Std.U8 64#usize
  load : ext.Load
  sid : Array Std.U8 64#usize
  tossed : Array Std.U8 64#usize
  stage : Std.U8
  draws : Option glaze_lasting.draws.Draws
  vectors : ring.Vectors
  weights : alloc.vec.Vec zq.Zq
  keyed : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  rest : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  ct : alloc.vec.Vec zq.Zq
  phase : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  squares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  y : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  z : alloc.vec.Vec Std.I128
  matrix : Option glaze_lasting.matrix.Matrix
  early : Option session.Early
  masks : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  pads : moulin_core.secret.Secret (alloc.vec.Vec zq.Zq)
  fresh : alloc.vec.Vec columns.Fresh
  keys : alloc.vec.Vec columns.Keys
  verdict : moulin_core.secret.Secret (Array Std.U64 2#usize)
  spent : Std.U64

/-- [glaze_lasting::session::Step]
    Source: 'glaze/lasting/src/session.rs' -/
@[discriminant isize]
inductive session.Step where
| Upload : session.Step
| Project : session.Step
| Early : session.Step
| Multiply : session.Step

end glaze_lasting
