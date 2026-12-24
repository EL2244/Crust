-- Written by code/translate.sh from the crate large-engine. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.LargeEngine.Funs
import Rust.LargeEngineKeys.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace large_engine

variable [X : large_engine.Ext]

/-- [large_engine::places::Class]
    Source: 'large-engine/src/places.rs' -/
structure places.Class where
  kind : Std.Usize
  ring : base.Ring
  steps : alloc.vec.Vec Std.Usize
  lanes : Std.Usize
  _fill : Array Std.U8 7#usize

/-- [large_engine::places::Stage]
    Source: 'large-engine/src/places.rs' -/
@[discriminant isize]
inductive places.Stage where
| Deal : places.Stage
| Places : places.Stage
| Notes : places.Stage
| Level : Std.Usize → places.Stage
| Echo : places.Stage
| Form : places.Stage
| Blind : places.Stage
| Last : places.Stage
| Over : places.Stage

/-- [large_engine::supply::Kind]
    Source: 'large-engine/src/supply.rs' -/
@[discriminant isize]
inductive supply.Kind where
| Wire : program.Shape → supply.Kind
| Aimed : program.Shape → supply.Kind
| Zero : Bool → supply.Kind
| Gate : supply.Kind

/-- [large_engine::supply::Frame]
    Source: 'large-engine/src/supply.rs' -/
structure supply.Frame where
  kind : supply.Kind
  start : Std.Usize
  free : Std.Usize
  extra : alloc.vec.Vec (Std.Usize × Std.Usize)
  left : alloc.vec.Vec Std.U8

/-- [large_engine::supply::Logs]
    Source: 'large-engine/src/supply.rs' -/
structure supply.Logs where
  log : Array Std.Usize 256#usize
  exp : Array Std.U8 255#usize

/-- [large_engine::supply::Fit]
    Source: 'large-engine/src/supply.rs' -/
structure supply.Fit where
  frame : supply.Frame
  from_free : base.Matrix
  from_values : base.Matrix
  from_unknowns : base.Matrix
  solve : base.Matrix

/-- [large_engine::supply::Fits]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Fits := alloc.vec.Vec (base.Ring × supply.Fit)

/-- [large_engine::supply::Dealt]
    Source: 'large-engine/src/supply.rs' -/
structure supply.Dealt (B : Type) (Clause0_Word : Type) where
  head : base.Planes B Clause0_Word
  tail : base.Planes B Clause0_Word
  groups : Std.Usize
  count : Std.Usize
  first : Std.Usize

/-- [large_engine::supply::Streams]
    Source: 'large-engine/src/supply.rs' -/
structure supply.Streams where
  «to» : alloc.vec.Vec mldsa.keccak.Stream
  «from» : alloc.vec.Vec mldsa.keccak.Stream
  groups : alloc.vec.Vec mldsa.keccak.Stream

/-- [large_engine::supply::Merge]
    Source: 'large-engine/src/supply.rs' -/
structure supply.Merge (B : Type) (Clause0_Word : Type) where
  kind : supply.Kind
  read : Option base.Matrix
  wedge : Bool
  dealt : supply.Dealt B Clause0_Word

/-- [large_engine::supply::Turns]
    Source: 'large-engine/src/supply.rs' -/
@[reducible]
def _root_.large_engine.supply.Turns := alloc.vec.Vec (Bool × supply.Frame)

end large_engine
