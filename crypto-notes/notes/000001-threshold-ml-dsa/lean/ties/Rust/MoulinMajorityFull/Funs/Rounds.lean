-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Wire
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- [moulin_majority_full::rounds::empty]:
    Source: 'moulin/majority-full/src/rounds.rs' -/
def _root_.moulin_majority_full.rounds.empty («name» : wire.Name) : Result (alloc.vec.Vec wire.Field) := do
  let f ←
    wire.Field.of (wire.Route.Echo «name») (alloc.vec.Vec.new wire.Vector)
  alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) f

/-- [moulin_majority_full::rounds::nonces]:
    Source: 'moulin/majority-full/src/rounds.rs' -/
def _root_.moulin_majority_full.rounds.nonces : Result wire.Field := do
  let v ← wire.Vector.bytes 64#usize
  let entry ← alloc.vec.Vec.push (alloc.vec.Vec.new wire.Vector) v
  let f ← wire.Field.of wire.Route.Listed entry
  wire.Field.between f quorum.Side.All quorum.Side.All

/-- [moulin_majority_full::rounds::between]:
    Source: 'moulin/majority-full/src/rounds.rs' -/
def _root_.moulin_majority_full.rounds.between
  («name» : wire.Name) («from» : quorum.Side) («to» : quorum.Side) :
  Result (alloc.vec.Vec wire.Field)
  := do
  let f ←
    wire.Field.of (wire.Route.Echo «name») (alloc.vec.Vec.new wire.Vector)
  let f1 ← wire.Field.between f «from» «to»
  alloc.vec.Vec.push (alloc.vec.Vec.new wire.Field) f1

/-- [moulin_majority_full::rounds::CIPHERTEXT]
    Source: 'moulin/majority-full/src/rounds.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority_full.rounds.CIPHERTEXT : Std.Usize := 1568#usize

end moulin_majority_full
