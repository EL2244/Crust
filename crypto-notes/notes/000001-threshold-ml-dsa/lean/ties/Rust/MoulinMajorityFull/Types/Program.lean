-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Field
import Rust.MoulinMajorityFull.Types.Secret
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::program::Wires]
    Source: 'moulin/majority-full/src/program.rs' -/
structure program.Wires where
  «at» : Std.U32
  len : Std.U32
  step : Std.U32
  listed : Std.U32

/-- [moulin_majority_full::program::Claims]
    Source: 'moulin/majority-full/src/program.rs' -/
structure program.Claims where
  x : program.Wires
  y : program.Wires
  v : program.Wires
  len : Std.U32
  per : Std.U32
  less : Std.U32

/-- [moulin_majority_full::program::Node]
    Source: 'moulin/majority-full/src/program.rs' -/
structure program.Node where
  out : Std.U32
  len : Std.U32
  kind : Std.Usize
  first : Std.Usize
  count : Std.Usize
  map : Std.Usize

/-- [moulin_majority_full::program::Mapping]
    Source: 'moulin/majority-full/src/program.rs' -/
@[discriminant isize]
inductive program.Mapping where
| Slots : program.Mapping
| Coefficients : program.Mapping
| Mixer : program.Mapping
| OneHot : program.Mapping

/-- [moulin_majority_full::program::By]
    Source: 'moulin/majority-full/src/program.rs' -/
structure program.By where
  scale : field.Fp
  first : Std.U32

/-- [moulin_majority_full::program::Wire]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Wire := Std.U32

/-- [moulin_majority_full::program::Term]
    Source: 'moulin/majority-full/src/program.rs' -/
def _root_.moulin_majority_full.program.Term := program.Wire × field.Fp

/-- [moulin_majority_full::program::Program]
    Source: 'moulin/majority-full/src/program.rs' -/
structure program.Program where
  points : secret.Secret (alloc.vec.Vec field.Fp)
  follows : Std.Usize
  received : Std.Usize
  signs : Std.Usize
  dealt : Array Std.Usize 2#usize
  taken : Array Std.Usize 2#usize
  wires : Std.Usize
  nodes : alloc.vec.Vec program.Node
  terms : alloc.vec.Vec program.Term
  inputs : alloc.vec.Vec (program.Wires × program.By)
  maps : alloc.vec.Vec program.Mapping
  floor : Std.Usize
  lists : alloc.vec.Vec program.Wire
  bounds : alloc.vec.Vec (Array Std.U32 2#usize)
  kept : alloc.vec.Vec field.Fp
  claims : alloc.vec.Vec program.Claims
  count : Std.Usize
  products : Std.Usize
  values : alloc.vec.Vec field.Fp
  used : alloc.vec.Vec Std.U64

/-- [moulin_majority_full::program::Masked]
    Source: 'moulin/majority-full/src/program.rs' -/
structure program.Masked where
  masks : core.ops.range.Range Std.Usize
  revealed : core.ops.range.Range Std.Usize
  values : program.Wires

/-- [moulin_majority_full::program::Dealt]
    Source: 'moulin/majority-full/src/program.rs' -/
@[discriminant isize]
inductive program.Dealt where
| Plain : program.Dealt
| Kept : program.Dealt

/-- [moulin_majority_full::program::Kept]
    Source: 'moulin/majority-full/src/program.rs' -/
@[reducible]
def _root_.moulin_majority_full.program.Kept := Std.U32

end moulin_majority_full
