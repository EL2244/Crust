-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Funs.Keys
import Rust.FlatVerifyRegistered.Funs.Mldsa
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::columns::present]:
    Source: 'aggregate/flat-verify/src/registered/columns.rs' -/
def _root_.aggregate_flat_verify_registered.registered.columns.present
  (keys1 : Slice keys.Key) (index : Std.Usize) : Result Bool := do
  let i := Slice.len keys1
  if index < i
  then
    let k ← Slice.index_usize keys1 index
    let b ← keys.Key.has_short_matrix k
    ok (¬ b)
  else ok false

/-- [aggregate_flat_verify_registered::registered::columns::coefficient]:
    Source: 'aggregate/flat-verify/src/registered/columns.rs' -/
def _root_.aggregate_flat_verify_registered.registered.columns.coefficient
  (keys1 : Slice keys.Key) (nibbles : Slice (Array Std.U32 256#usize))
  (column : Std.Usize) (index : Std.Usize) (l : Std.Usize) :
  Result Std.U64
  := do
  let row ← column / 4#usize
  let i ← column % 4#usize
  let i1 ← 64#usize * i
  let i2 ← i1 + l
  let i3 ← mldsa.L + 1#usize
  let i4 ← mldsa.K * i3
  if row = i4
  then
    let a ← Slice.index_usize nibbles index
    let i5 ← Array.index_usize a i2
    ok (UScalar.cast .U64 i5)
  else
    let b ← registered.columns.present keys1 index
    if b
    then
      let i5 ← mldsa.K * mldsa.L
      if row < i5
      then
        let k ← Slice.index_usize keys1 index
        let i6 ← row / mldsa.L
        let i7 ← row % mldsa.L
        let i8 ← keys.Key.value k i6 i7 i2
        ok (UScalar.cast .U64 i8)
      else
        if column < registered.RING_COLUMNS
        then
          let k ← Slice.index_usize keys1 index
          let i6 ← mldsa.K * mldsa.L
          let i7 ← row - i6
          let i8 ← keys.Key.value k i7 mldsa.L i2
          let i9 ← fq.subq 0#u32 i8
          ok (UScalar.cast .U64 i9)
        else
          let h ← column - registered.RING_COLUMNS
          let k ← Slice.index_usize keys1 index
          let i6 ← h / 64#usize
          let i7 ← h % 64#usize
          let i8 ← 64#usize * i7
          let i9 ← i8 + l
          keys.Key.matrix_value k i6 i9
    else ok 0#u64

/-- [aggregate_flat_verify_registered::registered::columns::nibbles_of]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/columns.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.columns.nibbles_of_loop.body
  (tr : Array Std.U8 64#usize) (iter : core.ops.range.Range Std.Usize)
  (row : Array Std.U32 256#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U32
    256#usize)) (Array Std.U32 256#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some u =>
    let i ← u / 2#usize
    let i1 ← Array.index_usize tr i
    let i2 ← u % 2#usize
    let i3 ← 4#usize * i2
    let i4 ← i1 >>> i3
    let i5 ← lift (i4 &&& 15#u8)
    let i6 ← lift (UScalar.cast .U32 i5)
    let a ← Array.update row u i6
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::registered::columns::nibbles_of]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/columns.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.columns.nibbles_of_loop
  (iter : core.ops.range.Range Std.Usize) (tr : Array Std.U8 64#usize)
  (row : Array Std.U32 256#usize) :
  Result (Array Std.U32 256#usize)
  := do
  loop
    (fun (iter1, row1) => registered.columns.nibbles_of_loop.body tr iter1
      row1)
    (iter, row)

/-- [aggregate_flat_verify_registered::registered::columns::nibbles_of]:
    Source: 'aggregate/flat-verify/src/registered/columns.rs' -/
def _root_.aggregate_flat_verify_registered.registered.columns.nibbles_of
  (tr : Array Std.U8 64#usize) : Result (Array Std.U32 256#usize) := do
  let row := Array.repeat 256#usize 0#u32
  registered.columns.nibbles_of_loop { start := 0#usize, «end» := 128#usize }
    tr row

/-- [aggregate_flat_verify_registered::registered::columns::nibble_row]:
    Source: 'aggregate/flat-verify/src/registered/columns.rs' -/
def _root_.aggregate_flat_verify_registered.registered.columns.nibble_row
  (keys1 : Slice keys.Key) (index : Std.Usize) :
  Result (Array Std.U32 256#usize)
  := do
  let row := Array.repeat 256#usize 0#u32
  let b ← registered.columns.present keys1 index
  let row1 ←
    if b
    then
      do
      let k ← Slice.index_usize keys1 index
      registered.columns.nibbles_of k.tr
    else
      do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32)) row
          { «end» := 128#usize }
      let a := Array.repeat 128#usize 16#u32
      let s1 ← lift (Array.to_slice a)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU32 s s1
      ok (index_mut_back s2)
  mldsa.ring.ntt row1

/-- [aggregate_flat_verify_registered::registered::columns::nibble_rows]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.columns.nibble_rows_loop.body
  (keys1 : Slice keys.Key) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U32 256#usize))) (alloc.vec.Vec (Array Std.U32 256#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some index =>
    let a ← registered.columns.nibble_row keys1 index
    let all1 ← alloc.vec.Vec.push all a
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::registered::columns::nibble_rows]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.columns.nibble_rows_loop
  (iter : core.ops.range.Range Std.Usize) (keys1 : Slice keys.Key)
  (all : alloc.vec.Vec (Array Std.U32 256#usize)) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  loop
    (fun (iter1, all1) => registered.columns.nibble_rows_loop.body keys1 iter1
      all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::registered::columns::nibble_rows]:
    Source: 'aggregate/flat-verify/src/registered/columns.rs' -/
def _root_.aggregate_flat_verify_registered.registered.columns.nibble_rows
  {T0 : Type} (runRunnerInst : run.Runner T0) (keys1 : Slice keys.Key)
  (n : Std.Usize) (run1 : T0) :
  Result (alloc.vec.Vec (Array Std.U32 256#usize))
  := do
  let i ← 1#usize <<< n
  registered.columns.nibble_rows_loop { start := 0#usize, «end» := i } keys1
    (alloc.vec.Vec.new (Array Std.U32 256#usize))

end aggregate_flat_verify_registered
