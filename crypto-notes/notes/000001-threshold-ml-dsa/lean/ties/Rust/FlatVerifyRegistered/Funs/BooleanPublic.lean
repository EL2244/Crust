-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.BooleanFixed
import Rust.FlatVerifyRegistered.Funs.BooleanForms
import Rust.FlatVerifyRegistered.Funs.BooleanTable
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::boolean::public::on_units]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/public.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.public.on_units_loop.body
  (message : Array Std.U64 27#usize) (bits : Slice e.E) (index : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize message i
    let e1 ← boolean.forms.subset bits i1
    let i2 ← boolean.fixed.public_lane i
    let e2 ← e.eq_at index i2
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e3
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::public::on_units]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/public.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.public.on_units_loop
  (iter : core.ops.range.Range Std.Usize) (message : Array Std.U64 27#usize)
  (bits : Slice e.E) (index : Slice e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => boolean.public.on_units_loop.body message bits index
      iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::public::on_units]:
    Source: 'aggregate/flat-verify/src/boolean/public.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.public.on_units
  (message : Array Std.U64 27#usize) (bits : Slice e.E) (index : Slice e.E) :
  Result e.E
  := do
  let i ← boolean.fixed.MESSAGE_WORDS - 1#usize
  boolean.public.on_units_loop { start := 0#usize, «end» := i } message bits
    index e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::public::value]:
    Source: 'aggregate/flat-verify/src/boolean/public.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.public.value
  (message : Option (Array Std.U64 27#usize)) (row : Slice e.E) :
  Result e.E
  := do
  match message with
  | none => ok e.E.ZERO
  | some message1 =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice e.E) row
        { «end» := 6#usize }
    let bits ← e.eq_table s
    let c ← Slice.index_usize row 6#usize
    let index ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) row
        { start := 7#usize }
    let s1 := alloc.vec.Vec.deref bits
    let i ← boolean.fixed.MESSAGE_WORDS - 1#usize
    let i1 ← Array.index_usize message1 i
    let e1 ← boolean.forms.subset s1 i1
    let e2 ← e.eq_at index boolean.fixed.PUBLIC_LONG
    let long ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let s2 := alloc.vec.Vec.deref bits
    let e3 ← boolean.public.on_units message1 s2 index
    let e4 ← e.E.Insts.CoreOpsArithMulEE.mul c e3
    let e5 ← e.E.plus_one c
    let e6 ← e.E.Insts.CoreOpsArithMulEE.mul e5 long
    e.E.Insts.CoreOpsArithAddEE.add e4 e6

/-- [aggregate_flat_verify_registered::boolean::public::registered_at]:
    Source: 'aggregate/flat-verify/src/boolean/public.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.public.registered_at
  (row : Slice e.E) (column : Slice e.E) (lambda : e.E) : Result e.E := do
  let bit ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) row { «end» := 6#usize }
  let c ← Slice.index_usize row 6#usize
  let index ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) row
      { start := 7#usize }
  let word ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) column { «end» := boolean.fixed.LOG_WORDS }
  let source ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) column
      { start := boolean.fixed.LOG_WORDS }
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) index
      { start := 3#usize }
  let i ← 4#usize * boolean.fixed.MU_UNIT
  let e1 ← e.eq_at s i
  let e2 ← e.E.Insts.CoreOpsArithMulEE.mul c e1
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) index { «end» := 3#usize }
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) word { «end» := 3#usize }
  let e3 ← e.eq_eval s1 s2
  let inputs ← e.E.Insts.CoreOpsArithMulEE.mul e2 e3
  let s3 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) word
      { start := 3#usize }
  let i1 ← boolean.fixed.MU_AT
  let i2 ← i1 / 8#usize
  let e4 ← e.eq_at s3 i2
  let s4 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) word
      { start := 3#usize }
  let i3 ← boolean.fixed.COMPUTED_MU_AT / 8#usize
  let e5 ← e.eq_at s4 i3
  let words1 ← e.E.Insts.CoreOpsArithAddEE.add e4 e5
  let e6 ← boolean.table.at row column lambda
  let e7 ← e.E.plus_one lambda
  let e8 ← e.E.Insts.CoreOpsArithMulEE.mul e7 inputs
  let e9 ← e.E.Insts.CoreOpsArithMulEE.mul e8 words1
  let e10 ← e.eq_eval bit source
  let e11 ← e.E.Insts.CoreOpsArithMulEE.mul e9 e10
  e.E.Insts.CoreOpsArithAddEE.add e6 e11

/-- [aggregate_flat_verify_registered::boolean::public::pinned]:
    Source: 'aggregate/flat-verify/src/boolean/public.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.public.pinned
  (registered1 : Bool) (row : Slice e.E) (column : Slice e.E) (lambda : e.E) :
  Result e.E
  := do
  if registered1
  then boolean.public.registered_at row column lambda
  else boolean.table.at row column lambda

end aggregate_flat_verify_registered
