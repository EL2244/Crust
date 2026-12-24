-- Written by code/translate.sh from the crate chain-core. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Chain.Types
import Rust.Chain.Ext
import Rust.Chain.Funs.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace chain_core

variable [X : Ext]

/-- [chain_core::bytes::same]: loop body 0:
    Source: 'core/src/bytes.rs' -/
@[rust_loop_body]
def _root_.chain_core.bytes.same_loop.body
  (a : Slice Std.U8) (b : Slice Std.U8) (equal : Bool) (i : Std.Usize) :
  Result (ControlFlow (Bool × Std.Usize) Bool)
  := do
  if equal
  then
    let i1 := Slice.len a
    if i < i1
    then
      let i2 ← Slice.index_usize a i
      let i3 ← Slice.index_usize b i
      let i4 ← i + 1#usize
      ok (cont (i2 = i3, i4))
    else ok (done true)
  else ok (done false)

/-- [chain_core::bytes::same]: loop 0:
    Source: 'core/src/bytes.rs' -/
@[rust_loop]
def _root_.chain_core.bytes.same_loop
  (a : Slice Std.U8) (b : Slice Std.U8) (equal : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (equal1, i1) => bytes.same_loop.body a b equal1 i1)
    (equal, i)

/-- [chain_core::bytes::same]:
    Source: 'core/src/bytes.rs' -/
def _root_.chain_core.bytes.same (a : Slice Std.U8) (b : Slice Std.U8) : Result Bool := do
  let i := Slice.len a
  let i1 := Slice.len b
  bytes.same_loop a b (i = i1) 0#usize

/-- [chain_core::bytes::put_u64]:
    Source: 'core/src/bytes.rs' -/
def _root_.chain_core.bytes.put_u64
  (out : alloc.vec.Vec Std.U8) (value : Std.U64) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let a ← lift (core.num.U64.to_be_bytes value)
  let s ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s

/-- [chain_core::bytes::get_u64]: loop body 0:
    Source: 'core/src/bytes.rs' -/
@[rust_loop_body]
def _root_.chain_core.bytes.get_u64_loop.body
  (input : Slice Std.U8) («at» : Std.Usize) (value : Std.U64) (i : Std.Usize) :
  Result (ControlFlow (Std.U64 × Std.Usize) Std.U64)
  := do
  if i < 8#usize
  then
    let i1 ← value <<< 8#i32
    let i2 ← «at» + i
    let i3 ← Slice.index_usize input i2
    let i4 ← lift (UScalar.cast .U64 i3)
    let value1 ← lift (i1 ||| i4)
    let i5 ← i + 1#usize
    ok (cont (value1, i5))
  else ok (done value)

/-- [chain_core::bytes::get_u64]: loop 0:
    Source: 'core/src/bytes.rs' -/
@[rust_loop]
def _root_.chain_core.bytes.get_u64_loop
  (input : Slice Std.U8) («at» : Std.Usize) (value : Std.U64) (i : Std.Usize) :
  Result Std.U64
  := do
  loop
    (fun (value1, i1) => bytes.get_u64_loop.body input «at» value1 i1)
    (value, i)

/-- [chain_core::bytes::get_u64]:
    Source: 'core/src/bytes.rs' -/
@[reducible]
def _root_.chain_core.bytes.get_u64
  (input : Slice Std.U8) («at» : Std.Usize) : Result Std.U64 := do
  bytes.get_u64_loop input «at» 0#u64 0#usize

/-- [chain_core::bytes::put_u16]:
    Source: 'core/src/bytes.rs' -/
def _root_.chain_core.bytes.put_u16
  (out : alloc.vec.Vec Std.U8) (value : Std.Usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let i ← value >>> 8#i32
  let i1 ← lift (UScalar.cast .U8 i)
  let out1 ← alloc.vec.Vec.push out i1
  let i2 ← lift (UScalar.cast .U8 value)
  alloc.vec.Vec.push out1 i2

/-- [chain_core::bytes::get_u16]:
    Source: 'core/src/bytes.rs' -/
def _root_.chain_core.bytes.get_u16 (input : Slice Std.U8) : Result Std.Usize := do
  let i ← Slice.index_usize input 0#usize
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← i1 * 256#usize
  let i3 ← Slice.index_usize input 1#usize
  let i4 ← lift (UScalar.cast .Usize i3)
  i2 + i4

/-- [chain_core::bytes::get_digest]:
    Source: 'core/src/bytes.rs' -/
def _root_.chain_core.bytes.get_digest
  (input : Slice Std.U8) («at» : Std.Usize) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let i ← «at» + DIGEST
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      Std.U8) input { start := «at», «end» := i }
  let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
  ok (to_slice_mut_back s2)

end chain_core
