-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.GlazeProof.Funs
import Rust.Glaze.Funs
import Rust.MoulinUnaided.Funs
import Rust.GlazeJoined.Funs
import Rust.GlazeLasting.Funs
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

namespace glaze_lasting_levers

/-- [glaze_lasting_levers::class::Class]
    Source: 'glaze/lasting-levers/src/class.rs' -/
@[discriminant isize]
inductive class.Class where
| A : class.Class
| B : class.Class
| C : class.Class
| HashedA : class.Class
| HashedB : class.Class
| HashedC : class.Class

/-- [glaze_lasting_levers::class::Constants]
    Source: 'glaze/lasting-levers/src/class.rs' -/
structure class.Constants where
  slots : Std.Usize
  rows : Std.Usize
  cut : Std.U32
  z_bits : Std.U32
  gram : Std.I128
  noise : glaze_lasting.params.Chain
  projection : glaze_lasting.params.Chain
  product : glaze_lasting.params.Chain
  lane : glaze_lasting.params.Chain
  beta_z : moulin_mpc.ring.int192.I192
  lane_bound : moulin_mpc.ring.int192.I192

/-- [glaze_lasting_levers::matrix::Matrix]
    Source: 'glaze/lasting-levers/src/matrix.rs' -/
structure matrix.Matrix where
  «class» : class.Class
  rows : Std.Usize
  n : Std.Usize
  g : alloc.vec.Vec Std.I16

/-- [glaze_lasting_levers::program::Times]
    Source: 'glaze/lasting-levers/src/program.rs' -/
structure program.Times where
  sum : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)
  squares : alloc.vec.Vec (Std.Usize × moulin_core.field.Fp)
  target : Std.Usize

/-- [glaze_lasting_levers::ring::Vectors]
    Source: 'glaze/lasting-levers/src/ring.rs' -/
structure ring.Vectors where
  samples : Std.Usize
  rank : Std.Usize
  hat : alloc.vec.Vec glaze_lasting.zq.four.Four

end glaze_lasting_levers
