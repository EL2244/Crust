-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::boolean::plain::turned]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.plain.turned_loop.body
  (t : Slice e.E) (x : e.E) («by» : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some d =>
    let e1 ← Slice.index_usize t d
    let e2 ← Slice.index_usize t d
    let i ← d + «by»
    let i1 ← i % 64#usize
    let e3 ← Slice.index_usize t i1
    let e4 ← e.E.Insts.CoreOpsArithAddEE.add e2 e3
    let e5 ← e.E.Insts.CoreOpsArithMulEE.mul x e4
    let e6 ← e.E.Insts.CoreOpsArithAddEE.add e1 e5
    let out1 ← alloc.vec.Vec.push out e6
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::boolean::plain::turned]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.plain.turned_loop
  (iter : core.ops.range.Range Std.Usize) (t : Slice e.E) (x : e.E)
  («by» : Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => boolean.plain.turned_loop.body t x «by» iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::boolean::plain::turned]:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.plain.turned
  (t : Slice e.E) (x : e.E) («by» : Std.Usize) :
  Result (alloc.vec.Vec e.E)
  := do
  let out := alloc.vec.Vec.with_capacity e.E 64#usize
  boolean.plain.turned_loop { start := 0#usize, «end» := 64#usize } t x «by»
    out

/-- [aggregate_flat_verify_registered::boolean::plain::correlate]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.plain.correlate_loop.body
  (p : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some k =>
    let s := alloc.vec.Vec.deref t
    let e1 ← Slice.index_usize p k
    let i ← 1#usize <<< k
    let t1 ← boolean.plain.turned s e1 i
    ok (cont (iter1, t1))

/-- [aggregate_flat_verify_registered::boolean::plain::correlate]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.plain.correlate_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice e.E)
  (t : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, t1) => boolean.plain.correlate_loop.body p iter1 t1)
    (iter, t)

/-- [aggregate_flat_verify_registered::boolean::plain::correlate]:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.plain.correlate
  (p : Slice e.E) (s : Slice e.E) : Result (alloc.vec.Vec e.E) := do
  let t ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone s
  let i := Slice.len p
  boolean.plain.correlate_loop { start := 0#usize, «end» := i } p t

/-- [aggregate_flat_verify_registered::boolean::plain::four]:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.plain.four
  (bytes : Slice Std.U8) («at» : Std.Usize) : Result Std.U32 := do
  let i ← Slice.index_usize bytes «at»
  let i1 ← «at» + 1#usize
  let i2 ← Slice.index_usize bytes i1
  let i3 ← «at» + 2#usize
  let i4 ← Slice.index_usize bytes i3
  let i5 ← «at» + 3#usize
  let i6 ← Slice.index_usize bytes i5
  ok (core.num.U32.from_le_bytes (Array.make 4#usize [ i, i2, i4, i6 ]))

/-- [aggregate_flat_verify_registered::boolean::plain::integer]:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.plain.integer
  (file : Slice Std.U8) (i : Std.Usize) : Result Std.Usize := do
  let i1 := Slice.len file
  let i2 ← i1 / 4#usize
  if i < i2
  then
    let i3 ← 4#usize * i
    let i4 ← boolean.plain.four file i3
    ok (UScalar.cast .Usize i4)
  else ok 0#usize

/-- [aggregate_flat_verify_registered::boolean::plain::or_zero]:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.plain.or_zero
  (values : Slice e.E) (i : Std.Usize) : Result e.E := do
  let i1 := Slice.len values
  if i < i1
  then Slice.index_usize values i
  else ok e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::plain::level]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.plain.level_loop.body
  (file : Slice Std.U8) («at» : Std.Usize) (x : e.E)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let s := alloc.vec.Vec.deref values
    let i1 ← 2#usize * i
    let i2 ← «at» + i1
    let i3 ← boolean.plain.integer file i2
    let low ← boolean.plain.or_zero s i3
    let s1 := alloc.vec.Vec.deref values
    let i4 ← 2#usize * i
    let i5 ← «at» + i4
    let i6 ← i5 + 1#usize
    let i7 ← boolean.plain.integer file i6
    let high ← boolean.plain.or_zero s1 i7
    let e1 ← e.E.Insts.CoreOpsArithAddEE.add low high
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul x e1
    let e3 ← e.E.Insts.CoreOpsArithAddEE.add low e2
    let values1 ← alloc.vec.Vec.push values e3
    ok (cont (iter1, values1))

/-- [aggregate_flat_verify_registered::boolean::plain::level]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.plain.level_loop
  (iter : core.ops.range.Range Std.Usize) (file : Slice Std.U8)
  («at» : Std.Usize) (x : e.E) (values : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, values1) => boolean.plain.level_loop.body file «at» x iter1
      values1)
    (iter, values)

/-- [aggregate_flat_verify_registered::boolean::plain::level]:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.boolean.plain.level
  (file : Slice Std.U8) («at» : Std.Usize) (nodes : Std.Usize) (x : e.E)
  (values : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  boolean.plain.level_loop { start := 0#usize, «end» := nodes } file «at» x
    values

/-- [aggregate_flat_verify_registered::boolean::plain::extension]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.plain.extension_loop.body
  (file : Slice Std.U8) (point : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (values : alloc.vec.Vec e.E)
  («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    Std.Usize) (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some l =>
    let i ← 2#usize * l
    let i1 ← i + 2#usize
    let nodes ← boolean.plain.integer file i1
    let i2 ← 2#usize * nodes
    let i3 ← «at» + i2
    let i4 := Slice.len file
    let i5 ← i4 / 4#usize
    if i3 <= i5
    then
      let i6 ← 2#usize * l
      let i7 ← i6 + 1#usize
      let i8 ← boolean.plain.integer file i7
      let e1 ← boolean.plain.or_zero point i8
      let values1 ← boolean.plain.level file «at» nodes e1 values
      let i9 ← 2#usize * nodes
      let at1 ← «at» + i9
      ok (cont (iter1, values1, at1))
    else ok (cont (iter1, values, «at»))

/-- [aggregate_flat_verify_registered::boolean::plain::extension]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.plain.extension_loop
  (iter : core.ops.range.Range Std.Usize) (file : Slice Std.U8)
  (point : Slice e.E) (values : alloc.vec.Vec e.E) («at» : Std.Usize) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, values1, at1) => boolean.plain.extension_loop.body file point
      iter1 values1 at1)
    (iter, values, «at»)

/-- [aggregate_flat_verify_registered::boolean::plain::extension]:
    Source: 'aggregate/flat-verify/src/boolean/plain.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.plain.extension
  (file : Slice Std.U8) (point : Slice e.E) : Result e.E := do
  let levels ← boolean.plain.integer file 0#usize
  let values ← alloc.vec.Vec.push (alloc.vec.Vec.new e.E) e.E.ZERO
  let e1 ← e.E.ONE
  let values1 ← alloc.vec.Vec.push values e1
  let i ← 2#usize * levels
  let «at» ← i + 2#usize
  let values2 ←
    boolean.plain.extension_loop { start := 0#usize, «end» := levels } file
      point values1 «at»
  let s := alloc.vec.Vec.deref values2
  let i1 ← 2#usize * levels
  let i2 ← i1 + 1#usize
  let i3 ← boolean.plain.integer file i2
  boolean.plain.or_zero s i3

end aggregate_flat_verify_registered
