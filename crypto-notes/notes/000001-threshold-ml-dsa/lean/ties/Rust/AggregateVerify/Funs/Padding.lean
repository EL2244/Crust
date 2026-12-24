-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::padding::pad]:
    Source: 'aggregate/verify/src/padding.rs' -/
def _root_.aggregate_verify.padding.pad
  (w : Array Std.U64 27#usize) (len : Std.Usize) :
  Result (Array Std.U64 27#usize)
  := do
  let i ← len % 8#usize
  let i1 ← 8#usize * i
  let i2 ← 31#u64 <<< i1
  let i3 ← len / 8#usize
  let i4 ← Array.index_usize w i3
  let i5 ← lift (i4 ^^^ i2)
  let (_, index_mut_back) ← Array.index_mut_usize w i3
  if len <= 71#usize
  then
    let i6 ← 128#u64 <<< 56#i32
    let w1 := index_mut_back i5
    let i7 ← Array.index_usize w1 8#usize
    let i8 ← lift (i7 ^^^ i6)
    Array.update w1 8#usize i8
  else
    let w1 := index_mut_back i5
    let i6 ← Array.index_usize w1 25#usize
    let i7 ← 128#u64 <<< 56#i32
    let i8 ← lift (i6 ^^^ i7)
    let w2 ← Array.update w1 25#usize i8
    Array.update w2 26#usize core.num.U64.MAX

/-- [aggregate_verify::padding::padded]:
    Source: 'aggregate/verify/src/padding.rs' -/
def _root_.aggregate_verify.padding.padded
  (len : Std.Usize) (body : Slice Std.U64) :
  Result (Array Std.U64 27#usize)
  := do
  let w := Array.repeat 27#usize 0#u64
  let i := Slice.len body
  let (s, index_mut_back) ←
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U64)) w { «end» := i }
  let s1 ← core.slice.Slice.copy_from_slice core.marker.CopyU64 s body
  let w1 := index_mut_back s1
  padding.pad w1 len

end aggregate_verify
