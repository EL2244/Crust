-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.OraclePlain
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::matrix::keep]:
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
def _root_.aggregate_flat_verify_registered.matrix.keep
  (kept : alloc.vec.Vec Std.U64) (pair : Std.U128) (i : Std.U32) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i1 ← fp.BITS * i
  let i2 ← pair >>> i1
  let i3 ← lift (UScalar.cast .U64 i2)
  let i4 ← 1#u64 <<< fp.BITS
  let draw ← i3 % i4
  let i5 ← fp.P
  if draw < i5
  then alloc.vec.Vec.push kept draw
  else ok kept

/-- [aggregate_flat_verify_registered::matrix::DEGREE]
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.matrix.DEGREE : Std.Usize := 4096#usize

/-- [aggregate_flat_verify_registered::matrix::kept]: loop body 0:
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.matrix.kept_loop.body
  (words1 : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (kept : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done kept)
  | some j =>
    let i ← 2#usize * j
    let i1 ← Slice.index_usize words1 i
    let i2 ← lift (UScalar.cast .U128 i1)
    let i3 ← 2#usize * j
    let i4 ← i3 + 1#usize
    let i5 ← Slice.index_usize words1 i4
    let i6 ← lift (UScalar.cast .U128 i5)
    let i7 ← i6 <<< 64#i32
    let pair ← i2 + i7
    let kept1 ← matrix.keep kept pair 0#u32
    let kept2 ← matrix.keep kept1 pair 1#u32
    let kept3 ← matrix.keep kept2 pair 2#u32
    ok (cont (iter1, kept3))

/-- [aggregate_flat_verify_registered::matrix::kept]: loop 0:
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.matrix.kept_loop
  (iter : core.ops.range.Range Std.Usize) (words1 : Slice Std.U64)
  (kept : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, kept1) => matrix.kept_loop.body words1 iter1 kept1)
    (iter, kept)

/-- [aggregate_flat_verify_registered::matrix::kept]:
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
def _root_.aggregate_flat_verify_registered.matrix.kept (words1 : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i ← 2#usize * matrix.DEGREE
  let i1 ← i + 19#usize
  let kept := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 := Slice.len words1
  let i3 ← i2 / 2#usize
  matrix.kept_loop { start := 0#usize, «end» := i3 } words1 kept

/-- [aggregate_flat_verify_registered::matrix::{aggregate_flat_verify_registered::matrix::Matrix}::from_words]:
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
def _root_.aggregate_flat_verify_registered.matrix.Matrix.from_words
  (words1 : Slice Std.U64) : Result (Option matrix.Matrix) := do
  let kept ← matrix.kept words1
  let i := alloc.vec.Vec.len kept
  let i1 ← 2#usize * matrix.DEGREE
  if i < i1
  then ok none
  else
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        Std.U64) kept { «end» := matrix.DEGREE }
    let v ← alloc.slice.Slice.to_vec core.clone.CloneU64 s
    let i2 ← 2#usize * matrix.DEGREE
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U64)
        kept { start := matrix.DEGREE, «end» := i2 }
    let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU64 s1
    ok (some { a := v, b := v1 })

/-- [aggregate_flat_verify_registered::matrix::{aggregate_flat_verify_registered::matrix::Matrix}::of]:
    Source: 'aggregate/flat-verify/src/matrix.rs' -/
def _root_.aggregate_flat_verify_registered.matrix.Matrix.of (address : Std.U64) : Result (Option matrix.Matrix) := do
  let v ← oracle.plain.pair_stream address
  let s := alloc.vec.Vec.deref v
  matrix.Matrix.from_words s

end aggregate_flat_verify_registered
