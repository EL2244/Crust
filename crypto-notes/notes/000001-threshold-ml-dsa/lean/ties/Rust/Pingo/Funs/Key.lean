-- Written by code/translate.sh from the crate pingo. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Pingo.Types
import Rust.Pingo.Models
import Rust.Pingo.Ext
import Rust.Pingo.Funs.Params
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace pingo

variable [X : Ext]

/-- [pingo::key::{pingo::key::Turn}::kappa_half]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Turn.kappa_half
  (self : key.Turn) : Result (Array Std.I64 128#usize) := do
  let out := Array.repeat 128#usize 0#i64
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let s1 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.I64)) self.shape.kappa
      { «end» := params.KAPPA }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyI64 s s1
  ok (to_slice_mut_back s2)

/-- [pingo::key::{pingo::key::Key}::pair]:
    Source: 'glaze/shared/src/key.rs' -/
def _root_.pingo.key.Key.pair (self : key.Key) (place : Std.Usize) : Result Std.U64 := do
  let i ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.set self.place
  let i1 ← 1#u64 <<< i
  let i2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
      self.set place
  let i3 ← 1#u64 <<< i2
  ok (i1 ||| i3)

end pingo
