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
import Rust.GlazeSamplesSetup.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::relation::values::Range]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
structure relation.values.Range where
  first : Std.Usize
  weights : alloc.vec.Vec Std.I64
  least : Std.I64
  free : Std.I64

/-- [glaze_lasting_samples::relation::Numbers]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Numbers where
  m0 : Std.I64
  m1 : Std.I64
  b : Std.I64
  constant : Std.I64
  slack : Std.I64
  tau : Std.I64

/-- [glaze_lasting_samples::relation::Statement]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Statement where
  context : Array Std.U8 70#usize
  binding : Array Std.U8 64#usize
  attempt : Std.U64
  numbers : relation.Numbers
  c : Array Std.I64 256#usize
  rotation : alloc.vec.Vec Std.I16
  toss : Array Std.U8 64#usize
  shifts : Array Std.U8 2#usize
  lambda : Array glaze_proof.field.Fp 4#usize
  score : glaze_proof.field.Fp
  link : Array glaze_proof.field.Fp 4#usize

/-- [glaze_lasting_samples::relation::values::Witness]
    Source: 'glaze/lasting-samples/src/relation/values.rs' -/
structure relation.values.Witness where
  values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  x : moulin_core.secret.Secret (alloc.vec.Vec Std.I32)

/-- [glaze_lasting_samples::relation::Block]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Block where
  context : Array Std.U8 70#usize
  seed : Array Std.U8 32#usize
  kappa : Array Std.I32 128#usize

/-- [glaze_lasting_samples::relation::Fail]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
@[discriminant isize]
inductive relation.Fail where
| Witness : relation.Fail
| Tries : relation.Fail
| Form : relation.Fail

/-- [glaze_lasting_samples::relation::Places]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Places where
  setup : Array Std.U8 64#usize
  run : Array Std.U8 64#usize
  prover : Std.Usize
  block : Std.Usize
  rank : Std.Usize

/-- [glaze_lasting_samples::relation::Proof]
    Source: 'glaze/lasting-samples/src/relation.rs' -/
structure relation.Proof where
  listed : alloc.vec.Vec Std.U8
  context : Array Std.U8 64#usize
  handed : alloc.vec.Vec (alloc.vec.Vec Std.U8)

end glaze_lasting_samples
