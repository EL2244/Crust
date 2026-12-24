-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
import Rust.Chain.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

variable [X : Ext]

/-- [chain_core::label::LABEL]
    Source: 'core/src/label.rs' -/
@[global_simps, irreducible] def _root_.chain_core.label.LABEL : Std.Usize := 64#usize

/-- [chain_core::label::TAG]
    Source: 'core/src/label.rs' -/
@[global_simps, irreducible] def _root_.chain_core.label.TAG : Std.U8 := 0#u8

/-- [chain_core::label::body]:
    Source: 'core/src/label.rs' -/
def _root_.chain_core.label.body
  (label1 : Array Std.U8 64#usize) (rest : Array Std.U8 48#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let data ← alloc.vec.Vec.push (alloc.vec.Vec.new Std.U8) label.TAG
  let s ← lift (Array.to_slice label1)
  let data1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data s
  let s1 ← lift (Array.to_slice rest)
  let data2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 data1 s1
  let s2 := alloc.vec.Vec.deref data2
  hash.data s2

end chain_core
