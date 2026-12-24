-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.GlazeLasting.Funs
import Rust.GlazeDealer.Funs
import Rust.GlazeJoinedKeys.Funs
import Rust.GlazeJoinedSign.Funs
import Rust.GlazeJoinedPool.Funs
import Rust.GlazeLastingStreams.Funs
import Rust.GlazeLastingMatrix.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::relation::Block]
    Source: 'glaze/lasting/src/relation.rs' -/
structure relation.Block where
  context : Array Std.U8 70#usize
  seed : Array Std.U8 32#usize
  kappa : Array Std.I32 128#usize

/-- [glaze_lasting::relation::Numbers]
    Source: 'glaze/lasting/src/relation.rs' -/
structure relation.Numbers where
  m0 : Std.I64
  m1 : Std.I64
  b : Std.I64
  constant : Std.I64
  slack : Std.I64
  n1 : Std.I64

/-- [glaze_lasting::relation::Statement]
    Source: 'glaze/lasting/src/relation.rs' -/
structure relation.Statement where
  context : Array Std.U8 70#usize
  binding : Array Std.U8 64#usize
  attempt : Std.U64
  numbers : relation.Numbers
  c : Array Std.I64 256#usize
  rotation : alloc.vec.Vec Std.I16
  shifts : Array Std.U8 2#usize
  lambda : Array glaze_proof.field.Fp 4#usize
  score : glaze_proof.field.Fp
  link : Array glaze_proof.field.Fp 4#usize

/-- [glaze_lasting::relation::tossed::Fixed]
    Source: 'glaze/lasting/src/relation/tossed.rs' -/
structure relation.tossed.Fixed where
  committed : glaze_joined.argument.Committed
  context : Array Std.U8 70#usize
  first : zeroize.Zeroizing (alloc.vec.Vec Std.U8)
  string : Array Std.U8 64#usize

/-- [glaze_lasting::relation::Sent]
    Source: 'glaze/lasting/src/relation.rs' -/
structure relation.Sent where
  root : Array Std.U8 64#usize
  test : alloc.vec.Vec glaze_proof.field.Fp
  block : Array Std.U8 64#usize
  leaf : alloc.vec.Vec glaze_proof.field.Fp
  salt : Array Std.U8 32#usize
  masked : alloc.vec.Vec glaze_proof.field.Fp
  z : alloc.vec.Vec Std.I64
  later : alloc.vec.Vec glaze_proof.field.Fp
  flips : alloc.vec.Vec Std.U8

/-- [glaze_lasting::relation::Trial]
    Source: 'glaze/lasting/src/relation.rs' -/
structure relation.Trial where
  g : alloc.vec.Vec Std.I16
  masked : alloc.vec.Vec glaze_proof.field.Fp
  z : alloc.vec.Vec Std.I64

/-- [glaze_lasting::relation::Pre]
    Source: 'glaze/lasting/src/relation.rs' -/
structure relation.Pre where
  a : Array Std.I32 257#usize
  j : Array Std.U8 2#usize
  e : glaze_proof.field.Fp
  mu : Array glaze_proof.field.Fp 4#usize

/-- [glaze_lasting::relation::Fail]
    Source: 'glaze/lasting/src/relation.rs' -/
@[discriminant isize]
inductive relation.Fail where
| Witness : relation.Fail
| Tries : relation.Fail
| Form : relation.Fail

/-- [glaze_lasting::relation::Opened]
    Source: 'glaze/lasting/src/relation.rs' -/
structure relation.Opened where
  block : Array Std.U8 64#usize
  leaf : Array Std.U8 64#usize

end glaze_lasting
