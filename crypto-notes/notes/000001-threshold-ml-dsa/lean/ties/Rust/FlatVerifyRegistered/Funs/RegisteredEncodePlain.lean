-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Registered
import Rust.FlatVerifyRegistered.Funs.RegisteredColumnsPlain
import Rust.FlatVerifyRegistered.Funs.RegisteredEncode
import Rust.FlatVerifyRegistered.Funs.Tree
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::encode::plain::chained]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.chained_loop.body
  (lists : Slice (alloc.vec.Vec (Array Std.U64 4#usize)))
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some i =>
    let v ← Slice.index_usize lists i
    let s := alloc.vec.Vec.deref v
    let all1 ←
      alloc.vec.Vec.extend_from_slice (core.clone.CloneArray 4#usize
        core.clone.CloneU64) all s
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::chained]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.chained_loop
  (iter : core.ops.range.Range Std.Usize)
  (lists : Slice (alloc.vec.Vec (Array Std.U64 4#usize)))
  (all : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, all1) => registered.encode.plain.chained_loop.body lists iter1
      all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::registered::encode::plain::chained]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.chained
  (lists : Slice (alloc.vec.Vec (Array Std.U64 4#usize))) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let i := Slice.len lists
  registered.encode.plain.chained_loop { start := 0#usize, «end» := i } lists
    (alloc.vec.Vec.new (Array Std.U64 4#usize))

/-- [aggregate_flat_verify_registered::registered::encode::plain::block_digest]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.block_digest_loop.body
  (start : oracle.plain.keyed.Start) (first : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (level : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done level)
  | some height =>
    let i ← first >>> height
    let s := alloc.vec.Vec.deref level
    let level1 ← tree.parents_of start registered.TREE height i s
    ok (cont (iter1, level1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::block_digest]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.block_digest_loop
  (iter : core.ops.range.Range Std.Usize) (start : oracle.plain.keyed.Start)
  (first : Std.Usize) (level : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, level1) => registered.encode.plain.block_digest_loop.body
      start first iter1 level1)
    (iter, level)

/-- [aggregate_flat_verify_registered::registered::encode::plain::block_digest]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.block_digest
  (start : oracle.plain.keyed.Start) (first : Std.Usize)
  (words1 : Slice Std.U64) :
  Result (Array Std.U64 4#usize)
  := do
  let level ←
    tree.leaves_from start registered.TREE first words1 registered.LEAF_WORDS
  let i ← registered.LOG_PLACES + 1#usize
  let level1 ←
    registered.encode.plain.block_digest_loop { start := 1#usize, «end» := i }
      start first level
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U64
    4#usize)) level1 0#usize

/-- [aggregate_flat_verify_registered::registered::encode::plain::row]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.row_loop.body
  (values : Slice (alloc.vec.Vec Std.U64)) (y : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (row : Array Std.U64 136#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U64
    136#usize)) (Array Std.U64 136#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some c =>
    let («at», _) ← registered.field c
    let v ← Slice.index_usize values c
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v y
    let i1 ← lift (UScalar.cast .U128 i)
    let i2 ← «at» % 64#usize
    let wide ← i1 <<< i2
    let i3 ← lift (UScalar.cast .U64 wide)
    let i4 ← «at» / 64#usize
    let i5 ← Array.index_usize row i4
    let i6 ← lift (i5 ||| i3)
    let row1 ← Array.update row i4 i6
    let i7 ← wide >>> 64#i32
    let i8 ← lift (UScalar.cast .U64 i7)
    let i9 ← «at» / 64#usize
    let i10 ← i9 + 1#usize
    let i11 ← Array.index_usize row1 i10
    let i12 ← lift (i11 ||| i8)
    let a ← Array.update row1 i10 i12
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::registered::encode::plain::row]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.row_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U64)) (y : Std.Usize)
  (row : Array Std.U64 136#usize) :
  Result (Array Std.U64 136#usize)
  := do
  loop
    (fun (iter1, row1) => registered.encode.plain.row_loop.body values y iter1
      row1)
    (iter, row)

/-- [aggregate_flat_verify_registered::registered::encode::plain::row]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.row
  (values : Slice (alloc.vec.Vec Std.U64)) (y : Std.Usize) :
  Result (Array Std.U64 136#usize)
  := do
  let row := Array.repeat 136#usize 0#u64
  let i ← registered.COLUMNS
  registered.encode.plain.row_loop { start := 0#usize, «end» := i } values y
    row

/-- [aggregate_flat_verify_registered::registered::encode::plain::rows]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.rows_loop.body
  (values : Slice (alloc.vec.Vec Std.U64)) (block : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (words1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words1)
  | some t =>
    let i ← registered.encode.BLOCK
    let i1 ← i * block
    let i2 ← i1 + t
    let a ← registered.encode.plain.row values i2
    let s ← lift (Array.to_slice a)
    let words2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 words1 s
    ok (cont (iter1, words2))

/-- [aggregate_flat_verify_registered::registered::encode::plain::rows]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.rows_loop
  (iter : core.ops.range.Range Std.Usize)
  (values : Slice (alloc.vec.Vec Std.U64)) (block : Std.Usize)
  (words1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words2) => registered.encode.plain.rows_loop.body values block
      iter1 words2)
    (iter, words1)

/-- [aggregate_flat_verify_registered::registered::encode::plain::rows]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.rows
  (values : Slice (alloc.vec.Vec Std.U64)) (block : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← registered.encode.BLOCK
  let i1 ← i * registered.LEAF_WORDS
  let words1 := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 ← registered.encode.BLOCK
  registered.encode.plain.rows_loop { start := 0#usize, «end» := i2 } values
    block words1

/-- [aggregate_flat_verify_registered::registered::encode::plain::add]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.add
  (M : Std.U64) (a : Std.U64) (b : Std.U64) : Result Std.U64 := do
  let sum ← a + b
  if sum < M
  then ok sum
  else sum - M

/-- [aggregate_flat_verify_registered::registered::encode::plain::split]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.split_loop.body
  (M : Std.U64) (m : Std.Usize) (s : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some i =>
    let low ← Slice.index_usize a i
    let i1 ← i + m
    let i2 ← Slice.index_usize a i1
    let high ← registered.encode.mul M i2 s
    let i3 ← registered.encode.plain.add M low high
    let a1 ← Slice.update a i i3
    let i4 ← M - high
    let i5 ← registered.encode.plain.add M low i4
    let i6 ← i + m
    let s1 ← Slice.update a1 i6 i5
    ok (cont (iter1, s1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::split]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.split_loop
  (M : Std.U64) (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (m : Std.Usize) (s : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => registered.encode.plain.split_loop.body M m s iter1 a1)
    (iter, a)

/-- [aggregate_flat_verify_registered::registered::encode::plain::split]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.split
  (M : Std.U64) (a : Slice Std.U64) (first : Std.Usize) (m : Std.Usize)
  (s : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← first + m
  registered.encode.plain.split_loop M { start := first, «end» := i } a m s

/-- [aggregate_flat_verify_registered::registered::encode::plain::layer]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.layer_loop.body
  (M : Std.U64) (b : Std.Usize) (factors : Slice Std.U64)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← b + 1#usize
    let i1 ← j <<< i
    let i2 ← 1#usize <<< b
    let i3 ← Slice.index_usize factors j
    let a1 ← registered.encode.plain.split M a i1 i2 i3
    ok (cont (iter1, a1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::layer]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.layer_loop
  (M : Std.U64) (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (b : Std.Usize) (factors : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => registered.encode.plain.layer_loop.body M b factors
      iter1 a1)
    (iter, a)

/-- [aggregate_flat_verify_registered::registered::encode::plain::layer]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.layer
  (M : Std.U64) (a : Slice Std.U64) (b : Std.Usize) (factors : Slice Std.U64) :
  Result (Slice Std.U64)
  := do
  let i := Slice.len factors
  registered.encode.plain.layer_loop M { start := 0#usize, «end» := i } a b
    factors

/-- [aggregate_flat_verify_registered::registered::encode::plain::COSET]
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[global_simps, irreducible]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.COSET : Result Std.Usize :=
  1#usize <<< registered.LOG_COSET

/-- [aggregate_flat_verify_registered::registered::encode::plain::fold_in]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.fold_in_loop.body
  (M : Std.U64) (column : Slice Std.U64) (first : Std.Usize) (step : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice Std.U64))
    (Slice Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some r =>
    let i ← first + r
    let i1 := Slice.len column
    let next ←
      if i < i1
      then do
           let i2 ← first + r
           Slice.index_usize column i2
      else ok 0#u64
    let i2 ← Slice.index_usize a r
    let i3 ← registered.encode.mul M i2 step
    let i4 ← registered.encode.plain.add M i3 next
    let s ← Slice.update a r i4
    ok (cont (iter1, s))

/-- [aggregate_flat_verify_registered::registered::encode::plain::fold_in]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.fold_in_loop
  (M : Std.U64) (iter : core.ops.range.Range Std.Usize) (a : Slice Std.U64)
  (column : Slice Std.U64) (first : Std.Usize) (step : Std.U64) :
  Result (Slice Std.U64)
  := do
  loop
    (fun (iter1, a1) => registered.encode.plain.fold_in_loop.body M column
      first step iter1 a1)
    (iter, a)

/-- [aggregate_flat_verify_registered::registered::encode::plain::fold_in]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.fold_in
  (M : Std.U64) (a : Slice Std.U64) (column : Slice Std.U64)
  (first : Std.Usize) (step : Std.U64) :
  Result (Slice Std.U64)
  := do
  let i ← registered.encode.plain.COSET
  registered.encode.plain.fold_in_loop M { start := 0#usize, «end» := i } a
    column first step

/-- [aggregate_flat_verify_registered::registered::encode::plain::folded]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.folded_loop.body
  (M : Std.U64) (column : Slice Std.U64) (step : Std.U64) (runs : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let i ← runs - 1#usize
    let i1 ← i - j
    let i2 ← registered.encode.plain.COSET
    let i3 ← i2 * i1
    let s1 ← registered.encode.plain.fold_in M s column i3 step
    let a1 := deref_mut_back s1
    ok (cont (iter1, a1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::folded]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.folded_loop
  (M : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (column : Slice Std.U64) (step : Std.U64) (a : alloc.vec.Vec Std.U64)
  (runs : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, a1) => registered.encode.plain.folded_loop.body M column step
      runs iter1 a1)
    (iter, a)

/-- [aggregate_flat_verify_registered::registered::encode::plain::folded]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.folded
  (M : Std.U64) (column : Slice Std.U64) (step : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← registered.encode.plain.COSET
  let a ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
  let i1 := Slice.len column
  let i2 ← registered.encode.plain.COSET
  let runs ← core.num.Usize.div_ceil i1 i2
  registered.encode.plain.folded_loop M { start := 0#usize, «end» := runs }
    column step a runs

/-- [aggregate_flat_verify_registered::registered::encode::plain::values]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.values_loop.body
  (M : Std.U64) (factors : Slice (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize) (a : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done a)
  | some j =>
    let i ← registered.LOG_COSET - 1#usize
    let b ← i - j
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut a)
    let v ← Slice.index_usize factors b
    let s1 := alloc.vec.Vec.deref v
    let s2 ← registered.encode.plain.layer M s b s1
    let a1 := deref_mut_back s2
    ok (cont (iter1, a1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::values]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.values_loop
  (M : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (factors : Slice (alloc.vec.Vec Std.U64)) (a : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, a1) => registered.encode.plain.values_loop.body M factors
      iter1 a1)
    (iter, a)

/-- [aggregate_flat_verify_registered::registered::encode::plain::values]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.values
  (M : Std.U64) (column : Slice Std.U64) (step : Std.U64)
  (factors : Slice (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let a ← registered.encode.plain.folded M column step
  registered.encode.plain.values_loop M
    { start := 0#usize, «end» := registered.LOG_COSET } factors a

/-- [aggregate_flat_verify_registered::registered::encode::plain::layer_factors]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.layer_factors_loop.body
  (M : Std.U64) (k : Std.Usize) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (factors : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done factors)
  | some j =>
    let i ← registered.encode.plain.COSET
    let i1 ← i * k
    let i2 ← b + 1#usize
    let i3 ← j <<< i2
    let i4 ← i1 + i3
    let i5 ← lift (UScalar.cast .U32 i4)
    let i6 ← registered.encode.point M i5
    let i7 ← 1#u64 <<< b
    let i8 ← registered.encode.pow M i6 i7
    let factors1 ← alloc.vec.Vec.push factors i8
    ok (cont (iter1, factors1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::layer_factors]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.layer_factors_loop
  (M : Std.U64) (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (b : Std.Usize) (factors : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, factors1) => registered.encode.plain.layer_factors_loop.body M
      k b iter1 factors1)
    (iter, factors)

/-- [aggregate_flat_verify_registered::registered::encode::plain::layer_factors]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.layer_factors
  (M : Std.U64) (k : Std.Usize) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i ← b + 1#usize
  let i1 ← registered.encode.plain.COSET
  let i2 ← i1 >>> i
  registered.encode.plain.layer_factors_loop M
    { start := 0#usize, «end» := i2 } k b (alloc.vec.Vec.new Std.U64)

/-- [aggregate_flat_verify_registered::registered::encode::plain::factors]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.factors_loop.body
  (M : Std.U64) (k : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some b =>
    let v ← registered.encode.plain.layer_factors M k b
    let all1 ← alloc.vec.Vec.push all v
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::factors]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.factors_loop
  (M : Std.U64) (iter : core.ops.range.Range Std.Usize) (k : Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, all1) => registered.encode.plain.factors_loop.body M k iter1
      all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::registered::encode::plain::factors]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.factors
  (M : Std.U64) (k : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  registered.encode.plain.factors_loop M
    { start := 0#usize, «end» := registered.LOG_COSET } k (alloc.vec.Vec.new
    (alloc.vec.Vec Std.U64))

/-- [aggregate_flat_verify_registered::registered::encode::plain::push_values]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.push_values_loop.body
  (M : Std.U64) (columns : registered.columns.plain.Columns) (step : Std.U64)
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec Std.U64))) (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some c =>
    let s ← registered.columns.plain.Columns.column columns c
    let s1 := alloc.vec.Vec.deref factors
    let v ← registered.encode.plain.values M s step s1
    let out1 ← alloc.vec.Vec.push out v
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::push_values]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.push_values_loop
  (M : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (columns : registered.columns.plain.Columns) (step : Std.U64)
  (factors : alloc.vec.Vec (alloc.vec.Vec Std.U64)) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, out1) => registered.encode.plain.push_values_loop.body M
      columns step factors iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::registered::encode::plain::push_values]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.push_values
  (M : Std.U64) (out : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (columns : registered.columns.plain.Columns) (first : Std.Usize)
  («end» : Std.Usize) (k : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  let i ← registered.encode.plain.COSET
  let i1 ← i * k
  let i2 ← lift (UScalar.cast .U32 i1)
  let i3 ← registered.encode.point M i2
  let i4 ← registered.encode.plain.COSET
  let i5 ← lift (UScalar.cast .U64 i4)
  let step ← registered.encode.pow M i3 i5
  let factors ← registered.encode.plain.factors M k
  registered.encode.plain.push_values_loop M { start := first, «end» } out
    columns step factors

/-- [aggregate_flat_verify_registered::registered::encode::plain::coset_values]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.coset_values
  (columns : registered.columns.plain.Columns) (k : Std.Usize) :
  Result (alloc.vec.Vec (alloc.vec.Vec Std.U64))
  := do
  if k >= registered.COSETS
  then
    let i ← registered.encode.plain.COSET
    let v ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
    let i1 ← registered.COLUMNS
    alloc.vec.from_elem (core.clone.CloneallocvecVec core.clone.CloneU64) v i1
  else
    let out ←
      registered.encode.plain.push_values 8380417#u64 (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U64)) columns 0#usize registered.RING_COLUMNS k
    let i ← registered.COLUMNS
    registered.encode.plain.push_values 2199021936641#u64 out columns
      registered.RING_COLUMNS i k

/-- [aggregate_flat_verify_registered::registered::encode::plain::coset_digests]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.coset_digests_loop.body
  (start : oracle.plain.keyed.Start) (k : Std.Usize)
  (values : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (iter : core.ops.range.Range Std.Usize)
  (digests : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U64 4#usize))) (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done digests)
  | some block =>
    let i ← registered.encode.plain.COSET
    let i1 ← i * k
    let i2 ← registered.encode.BLOCK
    let i3 ← i2 * block
    let i4 ← i1 + i3
    let s := alloc.vec.Vec.deref values
    let v ← registered.encode.plain.rows s block
    let s1 := alloc.vec.Vec.deref v
    let a ← registered.encode.plain.block_digest start i4 s1
    let digests1 ← alloc.vec.Vec.push digests a
    ok (cont (iter1, digests1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::coset_digests]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.coset_digests_loop
  (iter : core.ops.range.Range Std.Usize) (start : oracle.plain.keyed.Start)
  (k : Std.Usize) (values : alloc.vec.Vec (alloc.vec.Vec Std.U64))
  (digests : alloc.vec.Vec (Array Std.U64 4#usize)) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  loop
    (fun (iter1, digests1) => registered.encode.plain.coset_digests_loop.body
      start k values iter1 digests1)
    (iter, digests)

/-- [aggregate_flat_verify_registered::registered::encode::plain::coset_digests]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.coset_digests
  (start : oracle.plain.keyed.Start)
  (columns : registered.columns.plain.Columns) (k : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let values ← registered.encode.plain.coset_values columns k
  let i ← registered.encode.BLOCKS
  registered.encode.plain.coset_digests_loop { start := 0#usize, «end» := i }
    start k values (alloc.vec.Vec.new (Array Std.U64 4#usize))

/-- [aggregate_flat_verify_registered::registered::encode::plain::block_level]: loop body 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.block_level_loop.body
  (start : oracle.plain.keyed.Start)
  (columns : registered.columns.plain.Columns)
  (iter : core.ops.range.Range Std.Usize)
  (all : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 4#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (alloc.vec.Vec (Array Std.U64 4#usize)))) (alloc.vec.Vec (alloc.vec.Vec
    (Array Std.U64 4#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some k =>
    let v ← registered.encode.plain.coset_digests start columns k
    let all1 ← alloc.vec.Vec.push all v
    ok (cont (iter1, all1))

/-- [aggregate_flat_verify_registered::registered::encode::plain::block_level]: loop 0:
    Source: 'aggregate/flat-verify/src/run.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.encode.plain.block_level_loop
  (iter : core.ops.range.Range Std.Usize) (start : oracle.plain.keyed.Start)
  (columns : registered.columns.plain.Columns)
  (all : alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 4#usize))) :
  Result (alloc.vec.Vec (alloc.vec.Vec (Array Std.U64 4#usize)))
  := do
  loop
    (fun (iter1, all1) => registered.encode.plain.block_level_loop.body start
      columns iter1 all1)
    (iter, all)

/-- [aggregate_flat_verify_registered::registered::encode::plain::block_level]:
    Source: 'aggregate/flat-verify/src/registered/encode/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.encode.plain.block_level
  {T0 : Type} (runRunnerInst : run.Runner T0)
  (start : oracle.plain.keyed.Start)
  (columns : registered.columns.plain.Columns) (run1 : T0) :
  Result (alloc.vec.Vec (Array Std.U64 4#usize))
  := do
  let i ← registered.COSETS + 1#usize
  let cosets ←
    registered.encode.plain.block_level_loop { start := 0#usize, «end» := i }
      start columns (alloc.vec.Vec.new (alloc.vec.Vec (Array Std.U64 4#usize)))
  let s := alloc.vec.Vec.deref cosets
  registered.encode.plain.chained s

end aggregate_flat_verify_registered
