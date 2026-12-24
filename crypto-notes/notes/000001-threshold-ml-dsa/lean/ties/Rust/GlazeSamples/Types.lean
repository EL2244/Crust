-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.Mldsa.Funs
import Rust.Gauss.Funs
import Rust.GlazeProof.Funs
import Rust.Glaze.Funs
import Rust.MoulinUnaided.Funs
import Rust.GlazeJoined.Funs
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

namespace glaze_lasting_samples

/-- [glaze_lasting_samples::field::K]
    Source: 'glaze/lasting-samples/src/field.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.field.K := Array moulin_core.field.Fp 5#usize

/-- [glaze_lasting_samples::hash::Four]
    Source: 'glaze/lasting-samples/src/hash.rs' -/
structure hash.Four where
  sponges : glaze_lasting.lanes.Sponges 4#usize
  «at» : Std.Usize

/-- [glaze_lasting_samples::gauss::scan::Scan]
    Source: 'glaze/lasting-samples/src/gauss/scan.rs' -/
structure gauss.scan.Scan where
  streams : hash.Four
  room : moulin_core.gauss.scan.Room
  «at» : Std.Usize

/-- [glaze_lasting_samples::inner::Use]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
@[discriminant isize]
inductive inner.Use where
| Setup : inner.Use
| Upload : inner.Use
| Block : Std.Usize → inner.Use

/-- [glaze_lasting_samples::inner::Label]
    Source: 'glaze/lasting-samples/src/inner.rs' -/
structure inner.Label where
  setup : Array Std.U8 64#usize
  prover : Std.Usize
  run : Array Std.U8 64#usize
  «using» : inner.Use

/-- [glaze_lasting_samples::params::Form]
    Source: 'glaze/lasting-samples/src/params.rs' -/
structure params.Form where
  number : Std.U8
  rank : Std.Usize
  own : Std.Usize
  depths : Array Std.Usize 2#usize

/-- Trait declaration: [glaze_lasting_samples::wide::Modulus]
    Source: 'glaze/lasting-samples/src/wide.rs' -/
structure wide.Modulus (Self : Type) where
  CUT : Result Std.U32
  BITS : Result Std.U32
  CELL : Result moulin_mpc.ring.int192.I192
  coremarkerCopyInst : core.marker.Copy Self
  coredefaultDefaultInst : core.default.Default Self
  coreopsarithAddInst : moulin_core.core.ops.arith.Add Self Self Self
  coreopsarithSubInst : moulin_core.core.ops.arith.Sub Self Self Self
  coreopsarithMulInst : moulin_core.core.ops.arith.Mul Self Self Self
  zeroizeDefaultIsZeroesInst : zeroize.DefaultIsZeroes Self
  lifted : Self → Result moulin_mpc.ring.int192.I192
  split : moulin_mpc.ring.int192.I192 → Result (Self ×
    moulin_mpc.ring.int192.I192)
  small : Std.I64 → Result Self
  dot : Slice Self → Slice Self → Result Self
  pack : Slice Self → alloc.vec.Vec Std.U8 → Result (alloc.vec.Vec Std.U8)

end glaze_lasting_samples
