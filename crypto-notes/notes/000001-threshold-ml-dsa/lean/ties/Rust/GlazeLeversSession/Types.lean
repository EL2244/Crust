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
import Rust.GlazeSamplesTags.Funs
import Rust.GlazeSamplesInner.Funs
import Rust.GlazeSamplesStore.Funs
import Rust.GlazeSamplesSetup.Funs
import Rust.GlazeSamplesScore.Funs
import Rust.GlazeSamplesRelation.Funs
import Rust.GlazeSamplesMember.Funs
import Rust.GlazeSamplesRounds.Funs
import Rust.GlazeLeversLayout.Funs
import Rust.GlazeLasting.Models
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::check::Call]
    Source: 'glaze/lasting-levers/src/check.rs' -/
structure check.Call where
  context : Array Std.U8 64#usize
  beta : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)
  lasting : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)
  own : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  «class» : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  keys : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)

/-- [glaze_lasting_levers::check::Read]
    Source: 'glaze/lasting-levers/src/check.rs' -/
structure check.Read where
  call : check.Call
  messages : alloc.vec.Vec ((alloc.vec.Vec glaze_lasting.zq.Zq) ×
    (alloc.vec.Vec Std.U8) × (alloc.vec.Vec Std.U8))

/-- [glaze_lasting_levers::check::Tested]
    Source: 'glaze/lasting-levers/src/check.rs' -/
structure check.Tested where
  sums : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  «class» : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  failed : moulin_core.secret.Secret (Array Std.U64 1#usize)

/-- [glaze_lasting_levers::session::Macs]
    Source: 'glaze/lasting-levers/src/session.rs' -/
structure session.Macs where
  columns : Option (glaze_lasting_samples.samples.Table glaze_lasting.zq.Zq)
  joined : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)

/-- [glaze_lasting_levers::session::Early]
    Source: 'glaze/lasting-levers/src/session.rs' -/
structure session.Early where
  chi : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)
  back : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)
  lasting : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)
  beta : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)
  lanes : alloc.vec.Vec (alloc.vec.Vec glaze_lasting.zq.Zq)

/-- [glaze_lasting_levers::session::Session]
    Source: 'glaze/lasting-levers/src/session.rs' -/
structure session.Session where
  pairs : glaze_lasting.pairs.Pairs
  plan : session.Plan
  load : glaze_lasting.ext.Load
  sid : Array Std.U8 64#usize
  weighed : Array Std.U8 64#usize
  stage : Std.U8
  draws : Option glaze_lasting.draws.Draws
  vectors : ring.Vectors
  weights : alloc.vec.Vec glaze_lasting.zq.Zq
  keyed : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  rest : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  ct : alloc.vec.Vec glaze_lasting.zq.Zq
  phase : moulin_core.secret.Secret (alloc.vec.Vec Std.I64)
  slots : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  products : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  y : moulin_core.secret.Secret (alloc.vec.Vec moulin_mpc.ring.int192.I192)
  z : alloc.vec.Vec Std.I128
  matrix : Option glaze_lasting_levers.matrix.Matrix
  early : Option session.Early
  pads : moulin_core.secret.Secret (alloc.vec.Vec glaze_lasting.zq.Zq)
  held : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    glaze_lasting.zq.Zq))
  tags : alloc.vec.Vec session.Macs
  keys : alloc.vec.Vec session.Macs
  verdict : moulin_core.secret.Secret (Array Std.U64 2#usize)
  spent : Std.U64

/-- [glaze_lasting_levers::session::Step]
    Source: 'glaze/lasting-levers/src/session.rs' -/
@[discriminant isize]
inductive session.Step where
| Listed : session.Step
| Project : session.Step
| Early : session.Step

/-- [glaze_lasting_levers::session::Adder]
    Source: 'glaze/lasting-levers/src/session.rs' -/
structure session.Adder where
  form : moulin_core.pack.Vector
  sums : alloc.vec.Vec Std.U128

/-- [glaze_lasting_levers::session::Sums]
    Source: 'glaze/lasting-levers/src/session.rs' -/
structure session.Sums where
  adder : session.Adder
  forms : Array moulin_core.pack.Vector 2#usize
  signers : Std.Usize

/-- [glaze_lasting_levers::session::Carries]
    Source: 'glaze/lasting-levers/src/session.rs' -/
structure session.Carries where
  adder : session.Adder
  signers : Std.Usize

end glaze_lasting_levers
