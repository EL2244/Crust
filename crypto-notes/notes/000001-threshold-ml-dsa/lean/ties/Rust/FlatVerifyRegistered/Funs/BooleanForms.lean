-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.BooleanFixed
import Rust.FlatVerifyRegistered.Funs.BooleanPlain
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::boolean::forms::word_weight]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.word_weight_loop.body
  (p : Slice e.E) (iter : core.ops.range.Range Std.Usize) (weight : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weight)
  | some k =>
    let e1 ← Slice.index_usize p k
    let i ← 1#i32 <<< k
    let i1 ← 1#u64 <<< i
    let i2 ← lift (1#u64 ^^^ i1)
    let e2 ← e.E.mul_k e1 i2
    let e3 ← e.E.plus_one e2
    let weight1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign weight e3
    ok (cont (iter1, weight1))

/-- [aggregate_flat_verify_registered::boolean::forms::word_weight]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.word_weight_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice e.E) (weight : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, weight1) => boolean.forms.word_weight_loop.body p iter1
      weight1)
    (iter, weight)

/-- [aggregate_flat_verify_registered::boolean::forms::word_weight]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.word_weight (p : Slice e.E) : Result e.E := do
  let weight ← e.E.ONE
  let i := Slice.len p
  boolean.forms.word_weight_loop { start := 0#usize, «end» := i } p weight

/-- [aggregate_flat_verify_registered::boolean::forms::in_use]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.in_use_loop.body
  (p : Slice e.E) (s : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let e1 ← Slice.index_usize p k
    let set ← e.E.Insts.CoreOpsArithMulEE.mul e1 sum
    let i ← s >>> k
    let i1 ← lift (i &&& 1#usize)
    if i1 = 1#usize
    then
      let e2 ← Slice.index_usize p k
      let e3 ← e.E.plus_one e2
      let sum1 ← e.E.Insts.CoreOpsArithAddEE.add e3 set
      ok (cont (iter1, sum1))
    else
      let sum1 ← e.E.Insts.CoreOpsArithAddEE.add sum set
      ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::forms::in_use]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.in_use_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice e.E) (s : Std.Usize)
  (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => boolean.forms.in_use_loop.body p s iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::forms::in_use]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.in_use (p : Slice e.E) (s : Std.Usize) : Result e.E := do
  let i := Slice.len p
  let i1 ← s >>> i
  if i1 != 0#usize
  then e.E.ONE
  else
    let i2 := Slice.len p
    boolean.forms.in_use_loop { start := 0#usize, «end» := i2 } p s e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::forms::subset]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.subset_loop.body
  (x : Slice e.E) (m : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some b =>
    let i ← m >>> b
    let i1 ← lift (i &&& 1#u64)
    if i1 = 1#u64
    then
      let e1 ← Slice.index_usize x b
      let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
      ok (cont (iter1, sum1))
    else ok (cont (iter1, sum))

/-- [aggregate_flat_verify_registered::boolean::forms::subset]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.subset_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice e.E) (m : Std.U64)
  (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => boolean.forms.subset_loop.body x m iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::forms::subset]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.boolean.forms.subset (x : Slice e.E) (m : Std.U64) : Result e.E := do
  boolean.forms.subset_loop { start := 0#usize, «end» := 64#usize } x m
    e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::forms::dot_k]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.dot_k_loop.body
  (x : Slice e.E) (k : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (sum : e.PlainAcc) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.PlainAcc)
    e.PlainAcc)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e1 ← Slice.index_usize x i
    let i1 ← Slice.index_usize k i
    let sum1 ← e.PlainAcc.add_prod_k sum e1 i1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::forms::dot_k]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.dot_k_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice e.E) (k : Slice Std.U64)
  (sum : e.PlainAcc) :
  Result e.PlainAcc
  := do
  loop
    (fun (iter1, sum1) => boolean.forms.dot_k_loop.body x k iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::forms::dot_k]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.dot_k (x : Slice e.E) (k : Slice Std.U64) : Result e.E := do
  let sum ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let i := Slice.len k
  let sum1 ← boolean.forms.dot_k_loop { start := 0#usize, «end» := i } x k sum
  e.PlainAcc.reduce sum1

/-- [aggregate_flat_verify_registered::boolean::forms::zk_high]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.zk_high (x : Slice e.E) : Result e.E := do
  let s ← lift (Array.to_slice boolean.fixed.ZK_HIGH)
  let e1 ← boolean.forms.dot_k x s
  let e2 ← boolean.fixed.TWIST
  e.E.Insts.CoreOpsArithMulEE.mul e2 e1

/-- [aggregate_flat_verify_registered::boolean::forms::zk_at]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.zk_at (lanes1 : Slice e.E) : Result e.E := do
  let s ← lift (Array.to_slice boolean.fixed.ZK_LOW)
  let e1 ← boolean.forms.dot_k lanes1 s
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) lanes1
      { start := 16#usize }
  let e2 ← boolean.forms.zk_high s1
  e.E.Insts.CoreOpsArithAddEE.add e1 e2

/-- [aggregate_flat_verify_registered::boolean::forms::subspace_values]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.subspace_values_loop.body
  (iter : core.ops.range.Range Std.Usize) («at» : Array e.E 7#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array e.E 7#usize))
    (Array e.E 7#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some k =>
    let e1 ← Array.index_usize «at» k
    let e2 ← e.E.sq e1
    let e3 ← Array.index_usize «at» k
    let e4 ← e.E.Insts.CoreOpsArithAddEE.add e2 e3
    let i ← Array.index_usize boolean.fixed.STEP k
    let e5 ← e.E.mul_k e4 i
    let i1 ← k + 1#usize
    let a ← Array.update «at» i1 e5
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::boolean::forms::subspace_values]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.subspace_values_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Array e.E 7#usize) :
  Result (Array e.E 7#usize)
  := do
  loop
    (fun (iter1, at1) => boolean.forms.subspace_values_loop.body iter1 at1)
    (iter, «at»)

/-- [aggregate_flat_verify_registered::boolean::forms::subspace_values]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.subspace_values (z : e.E) : Result (Array e.E 7#usize) := do
  let «at» := Array.repeat 7#usize z
  boolean.forms.subspace_values_loop { start := 0#usize, «end» := 6#usize }
    «at»

/-- [aggregate_flat_verify_registered::boolean::forms::side]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.side
  («at» : Array e.E 7#usize) (k : Std.Usize) (h : Std.Usize) : Result e.E := do
  let e1 ← Array.index_usize «at» k
  let i ← boolean.fixed.what k h
  let i1 ← lift (1#u64 ^^^ i)
  let e2 ← e.E.from_k i1
  e.E.Insts.CoreOpsArithAddEE.add e1 e2

/-- [aggregate_flat_verify_registered::boolean::forms::skip_fold]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.skip_fold_loop.body
  (g : Slice e.E) («at» : Array e.E 7#usize) (k : Std.Usize) (half : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let i ← 2#usize * h
    let low ← Slice.index_usize g i
    let i1 ← 2#usize * h
    let i2 ← i1 + 1#usize
    let high ← Slice.index_usize g i2
    let i3 ← half + h
    let e1 ← boolean.forms.side «at» k i3
    let e2 ← e.E.Insts.CoreOpsArithAddEE.add low high
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let e4 ← e.E.Insts.CoreOpsArithAddEE.add high e3
    let out1 ← alloc.vec.Vec.push out e4
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::boolean::forms::skip_fold]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.skip_fold_loop
  (iter : core.ops.range.Range Std.Usize) (g : Slice e.E)
  («at» : Array e.E 7#usize) (k : Std.Usize) (half : Std.Usize)
  (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => boolean.forms.skip_fold_loop.body g «at» k half iter1
      out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::boolean::forms::skip_fold]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.skip_fold
  (g : Slice e.E) («at» : Array e.E 7#usize) (k : Std.Usize) :
  Result (alloc.vec.Vec e.E)
  := do
  let i := Slice.len g
  let half ← i / 2#usize
  let out := alloc.vec.Vec.with_capacity e.E half
  boolean.forms.skip_fold_loop { start := 0#usize, «end» := half } g «at» k
    half out

/-- [aggregate_flat_verify_registered::boolean::forms::with_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.with_sum_loop.body
  (g : alloc.vec.Vec e.E) (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) g i
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::forms::with_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.with_sum_loop
  (iter : core.ops.range.Range Std.Usize) (g : alloc.vec.Vec e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => boolean.forms.with_sum_loop.body g iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::forms::with_sum]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.with_sum
  (g : alloc.vec.Vec e.E) : Result (alloc.vec.Vec e.E) := do
  let i := alloc.vec.Vec.len g
  let sum ←
    boolean.forms.with_sum_loop { start := 0#usize, «end» := i } g e.E.ZERO
  alloc.vec.Vec.push g sum

/-- [aggregate_flat_verify_registered::boolean::forms::skip_value]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.skip_value_loop.body
  («at» : Array e.E 7#usize) (iter : core.ops.range.Range Std.Usize)
  (g : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done g)
  | some k =>
    let s := alloc.vec.Vec.deref g
    let g1 ← boolean.forms.skip_fold s «at» k
    ok (cont (iter1, g1))

/-- [aggregate_flat_verify_registered::boolean::forms::skip_value]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.skip_value_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Array e.E 7#usize)
  (g : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, g1) => boolean.forms.skip_value_loop.body «at» iter1 g1)
    (iter, g)

/-- [aggregate_flat_verify_registered::boolean::forms::skip_value]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.skip_value
  (g : alloc.vec.Vec e.E) («at» : Array e.E 7#usize) : Result e.E := do
  let g1 ← boolean.forms.with_sum g
  let g2 ←
    boolean.forms.skip_value_loop { start := 0#usize, «end» := 6#usize } «at»
      g1
  let e1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) g2 0#usize
  let e2 ← Array.index_usize «at» 6#usize
  e.E.Insts.CoreOpsArithMulEE.mul e1 e2

/-- [aggregate_flat_verify_registered::boolean::forms::lagrange_split]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.lagrange_split_loop.body
  (lag : Slice e.E) («at» : Array e.E 7#usize) (k : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some h =>
    let e1 ← Slice.index_usize lag h
    let e2 ← boolean.forms.side «at» k h
    let low ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let out1 ← alloc.vec.Vec.push out low
    let e3 ← Slice.index_usize lag h
    let e4 ← e.E.Insts.CoreOpsArithAddEE.add low e3
    let out2 ← alloc.vec.Vec.push out1 e4
    ok (cont (iter1, out2))

/-- [aggregate_flat_verify_registered::boolean::forms::lagrange_split]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.lagrange_split_loop
  (iter : core.ops.range.Range Std.Usize) (lag : Slice e.E)
  («at» : Array e.E 7#usize) (k : Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => boolean.forms.lagrange_split_loop.body lag «at» k
      iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::boolean::forms::lagrange_split]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.lagrange_split
  (lag : Slice e.E) («at» : Array e.E 7#usize) (k : Std.Usize) :
  Result (alloc.vec.Vec e.E)
  := do
  let i := Slice.len lag
  let i1 ← 2#usize * i
  let out := alloc.vec.Vec.with_capacity e.E i1
  let i2 := Slice.len lag
  boolean.forms.lagrange_split_loop { start := 0#usize, «end» := i2 } lag «at»
    k out

/-- [aggregate_flat_verify_registered::boolean::forms::lagrange]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.lagrange_loop.body
  («at» : Array e.E 7#usize) (iter : core.ops.range.Range Std.Usize)
  (lag : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done lag)
  | some j =>
    let s := alloc.vec.Vec.deref lag
    let i ← 5#usize - j
    let lag1 ← boolean.forms.lagrange_split s «at» i
    ok (cont (iter1, lag1))

/-- [aggregate_flat_verify_registered::boolean::forms::lagrange]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.lagrange_loop
  (iter : core.ops.range.Range Std.Usize) («at» : Array e.E 7#usize)
  (lag : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, lag1) => boolean.forms.lagrange_loop.body «at» iter1 lag1)
    (iter, lag)

/-- [aggregate_flat_verify_registered::boolean::forms::lagrange]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.lagrange
  («at» : Array e.E 7#usize) : Result (alloc.vec.Vec e.E) := do
  let e1 ← e.E.ONE
  let lag ← alloc.vec.Vec.push (alloc.vec.Vec.new e.E) e1
  boolean.forms.lagrange_loop { start := 0#usize, «end» := 6#usize } «at» lag

/-- [aggregate_flat_verify_registered::boolean::forms::lane_weights]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.lane_weights_loop.body
  (zy : Slice e.E) (quadratic : Array e.E 5#usize)
  (iter : core.ops.range.Range Std.Usize) (wb1 : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done wb1)
  | some i =>
    let i1 ← i / 5#usize
    let e1 ← Slice.index_usize zy i1
    let i2 ← i % 5#usize
    let e2 ← Array.index_usize quadratic i2
    let i3 ← i % 5#usize
    let i4 ← Array.index_usize boolean.fixed.DELTA i3
    let e3 ← e.E.mul_k e2 i4
    let e4 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e3
    let wb11 ← alloc.vec.Vec.push wb1 e4
    ok (cont (iter1, wb11))

/-- [aggregate_flat_verify_registered::boolean::forms::lane_weights]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.lane_weights_loop
  (iter : core.ops.range.Range Std.Usize) (zy : Slice e.E)
  (quadratic : Array e.E 5#usize) (wb1 : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, wb11) => boolean.forms.lane_weights_loop.body zy quadratic
      iter1 wb11)
    (iter, wb1)

/-- [aggregate_flat_verify_registered::boolean::forms::lane_weights]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.lane_weights
  (al : Slice e.E) (zy : Slice e.E) : Result (alloc.vec.Vec e.E) := do
  let e1 ← Slice.index_usize al 1#usize
  let e2 ← Slice.index_usize al 3#usize
  let e3 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
  let e4 ← Slice.index_usize al 2#usize
  let e5 ← Slice.index_usize al 3#usize
  let e6 ← e.E.Insts.CoreOpsArithAddEE.add e4 e5
  let e7 ← Slice.index_usize al 0#usize
  let e8 ← Slice.index_usize al 2#usize
  let e9 ← e.E.Insts.CoreOpsArithAddEE.add e7 e8
  let e10 ← Slice.index_usize al 1#usize
  let e11 ← Slice.index_usize al 0#usize
  let wb1 := alloc.vec.Vec.with_capacity e.E 25#usize
  boolean.forms.lane_weights_loop { start := 0#usize, «end» := 25#usize } zy
    (Array.make 5#usize [ e3, e6, e9, e10, e11 ]) wb1

/-- [aggregate_flat_verify_registered::boolean::forms::columns]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.columns_loop.body
  (w : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (sums : Array e.E 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array e.E 5#usize))
    (Array e.E 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some x =>
    let e1 ← Slice.index_usize w x
    let i ← x + 5#usize
    let e2 ← Slice.index_usize w i
    let e3 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    let i1 ← x + 10#usize
    let e4 ← Slice.index_usize w i1
    let e5 ← e.E.Insts.CoreOpsArithAddEE.add e3 e4
    let i2 ← x + 15#usize
    let e6 ← Slice.index_usize w i2
    let e7 ← e.E.Insts.CoreOpsArithAddEE.add e5 e6
    let i3 ← x + 20#usize
    let e8 ← Slice.index_usize w i3
    let e9 ← e.E.Insts.CoreOpsArithAddEE.add e7 e8
    let a ← Array.update sums x e9
    ok (cont (iter1, a))

/-- [aggregate_flat_verify_registered::boolean::forms::columns]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.columns_loop
  (iter : core.ops.range.Range Std.Usize) (w : Slice e.E)
  (sums : Array e.E 5#usize) :
  Result (Array e.E 5#usize)
  := do
  loop
    (fun (iter1, sums1) => boolean.forms.columns_loop.body w iter1 sums1)
    (iter, sums)

/-- [aggregate_flat_verify_registered::boolean::forms::columns]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.columns (w : Slice e.E) : Result (Array e.E 5#usize) := do
  let sums := Array.repeat 5#usize e.E.ZERO
  boolean.forms.columns_loop { start := 0#usize, «end» := 5#usize } w sums

/-- [aggregate_flat_verify_registered::boolean::forms::by_side]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.by_side_loop.body
  (wb1 : Slice e.E) (r : Slice e.E) (w : Slice e.E)
  (column : Array e.E 5#usize) (iter : core.ops.range.Range Std.Usize)
  (s0 : e.PlainAcc) (s1 : e.PlainAcc) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.PlainAcc ×
    e.PlainAcc) (e.PlainAcc × e.PlainAcc))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (s0, s1))
  | some i =>
    let turn ← Array.index_usize boolean.fixed.RHO i
    let x ← i % 5#usize
    let «to» ← boolean.fixed.lane_after_pi i
    let e1 ← Slice.index_usize r turn
    let e2 ← Slice.index_usize w i
    let i1 ← x + 4#usize
    let i2 ← i1 % 5#usize
    let e3 ← Array.index_usize column i2
    let e4 ← e.E.Insts.CoreOpsArithAddEE.add e2 e3
    let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e4
    let i3 ← turn + 1#usize
    let e6 ← Slice.index_usize r i3
    let i4 ← x + 1#usize
    let i5 ← i4 % 5#usize
    let e7 ← Array.index_usize column i5
    let e8 ← e.E.Insts.CoreOpsArithMulEE.mul e6 e7
    let u ← e.E.Insts.CoreOpsArithAddEE.add e5 e8
    let i6 ← Array.index_usize boolean.fixed.WB0 «to»
    let s01 ← e.PlainAcc.add_prod_k s0 u i6
    let e9 ← Slice.index_usize wb1 «to»
    let s11 ← e.PlainAcc.add_prod s1 u e9
    ok (cont (iter1, s01, s11))

/-- [aggregate_flat_verify_registered::boolean::forms::by_side]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.by_side_loop
  (iter : core.ops.range.Range Std.Usize) (wb1 : Slice e.E) (r : Slice e.E)
  (w : Slice e.E) (column : Array e.E 5#usize) (s0 : e.PlainAcc)
  (s1 : e.PlainAcc) :
  Result (e.PlainAcc × e.PlainAcc)
  := do
  loop
    (fun (iter1, s01, s11) => boolean.forms.by_side_loop.body wb1 r w column
      iter1 s01 s11)
    (iter, s0, s1)

/-- [aggregate_flat_verify_registered::boolean::forms::by_side]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.by_side
  (wb1 : Slice e.E) (r : Slice e.E) (w : Slice e.E) : Result (e.E × e.E) := do
  let column ← boolean.forms.columns w
  let s0 ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let s1 ← e.PlainAcc.Insts.CoreDefaultDefault.default
  let (s01, s11) ←
    boolean.forms.by_side_loop { start := 0#usize, «end» := 25#usize } wb1 r w
      column s0 s1
  let e1 ← e.PlainAcc.reduce s01
  let e2 ← e.PlainAcc.reduce s11
  ok (e1, e2)

/-- [aggregate_flat_verify_registered::boolean::forms::shifted]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.shifted_loop.body
  (q : Slice e.E) (e1 : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some u =>
    let t ← boolean.fixed.ROUNDS * u
    let i ← t + 1#usize
    let i1 ← t + boolean.fixed.ROUNDS
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        e.E) q { start := i, «end» := i1 }
    let i2 ← t + boolean.fixed.ROUNDS
    let i3 ← i2 - 1#usize
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        e.E) e1 { start := t, «end» := i3 }
    let e2 ← e.plain.dot s s1
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::forms::shifted]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.shifted_loop
  (iter : core.ops.range.Range Std.Usize) (q : Slice e.E) (e1 : Slice e.E)
  (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => boolean.forms.shifted_loop.body q e1 iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::forms::shifted]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.boolean.forms.shifted (q : Slice e.E) (e1 : Slice e.E) : Result e.E := do
  boolean.forms.shifted_loop { start := 0#usize, «end» := boolean.fixed.UNITS }
    q e1 e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::forms::over_units]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.over_units_loop.body
  (q : Slice e.E) (j : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some u =>
    let i ← boolean.fixed.ROUNDS * u
    let i1 ← i + j
    let e1 ← Slice.index_usize q i1
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::forms::over_units]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.over_units_loop
  (iter : core.ops.range.Range Std.Usize) (q : Slice e.E) (j : Std.Usize)
  (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => boolean.forms.over_units_loop.body q j iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::forms::over_units]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.boolean.forms.over_units (q : Slice e.E) (j : Std.Usize) : Result e.E := do
  boolean.forms.over_units_loop
    { start := 0#usize, «end» := boolean.fixed.UNITS } q j e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::forms::first_steps]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.first_steps_loop.body
  (p : Slice e.E) (q0 : Slice e.E) (q1 : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (a : e.E) (b : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E × e.E) (e.E ×
    e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (a, b))
  | some u =>
    let weight ← e.eq_at p u
    let i ← boolean.fixed.ROUNDS * u
    let e1 ← Slice.index_usize q0 i
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul weight e1
    let a1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign a e2
    let i1 ← boolean.fixed.ROUNDS * u
    let e3 ← Slice.index_usize q1 i1
    let e4 ← e.E.Insts.CoreOpsArithMulEE.mul weight e3
    let b1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign b e4
    ok (cont (iter1, a1, b1))

/-- [aggregate_flat_verify_registered::boolean::forms::first_steps]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.first_steps_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice e.E) (q0 : Slice e.E)
  (q1 : Slice e.E) (a : e.E) (b : e.E) :
  Result (e.E × e.E)
  := do
  loop
    (fun (iter1, a1, b1) => boolean.forms.first_steps_loop.body p q0 q1 iter1
      a1 b1)
    (iter, a, b)

/-- [aggregate_flat_verify_registered::boolean::forms::first_steps]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.boolean.forms.first_steps
  (p : Slice e.E) (q0 : Slice e.E) (q1 : Slice e.E) : Result (e.E × e.E) := do
  boolean.forms.first_steps_loop
    { start := 0#usize, «end» := boolean.fixed.UNITS } p q0 q1 e.E.ZERO
    e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::forms::{aggregate_flat_verify_registered::boolean::forms::Drawn}::new]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.Drawn.new
  (lag : alloc.vec.Vec e.E) (al : alloc.vec.Vec e.E) (rt : Slice e.E)
  (zt : Slice e.E) (zy : alloc.vec.Vec e.E) :
  Result boolean.forms.Drawn
  := do
  let s := alloc.vec.Vec.deref al
  let s1 := alloc.vec.Vec.deref zy
  let wb1 ← boolean.forms.lane_weights s s1
  let v ← e.eq_table rt
  let v1 ← e.eq_table zt
  ok { lag, al, rt := v, zt := v1, zy, wb1 }

/-- [aggregate_flat_verify_registered::boolean::forms::{aggregate_flat_verify_registered::boolean::forms::Drawn}::rr]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.Drawn.rr
  (self : boolean.forms.Drawn) (column : Slice e.E) : Result e.E := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) column { «end» := boolean.fixed.LOG_ROW_SLOTS }
  let steps ← e.eq_table s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) column
      { start := boolean.fixed.LOG_ROW_SLOTS, «end» := boolean.fixed.LOG_WORDS
      }
  let lanes1 ← e.eq_table s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) column
      { start := boolean.fixed.LOG_WORDS }
  let s3 := alloc.vec.Vec.deref self.lag
  let r ← boolean.plain.correlate s2 s3
  let s4 := alloc.vec.Vec.deref self.wb1
  let s5 := alloc.vec.Vec.deref r
  let s6 := alloc.vec.Vec.deref lanes1
  let (s0, s11) ← boolean.forms.by_side s4 s5 s6
  let i ← boolean.fixed.ROUNDS * boolean.fixed.UNITS
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      self.rt { «end» := i }
  let i1 ← boolean.fixed.ROUNDS * boolean.fixed.UNITS
  let s8 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      steps { «end» := i1 }
  let same ← e.plain.dot s7 s8
  let s9 := alloc.vec.Vec.deref lanes1
  let s10 ← lift (Array.to_slice boolean.fixed.WO)
  let e1 ← boolean.forms.dot_k s9 s10
  let e2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) r 0#usize
  let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
  let outputs ← e.E.Insts.CoreOpsArithMulEE.mul e3 same
  let e4 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) self.al
      4#usize
  let s12 := alloc.vec.Vec.deref self.rt
  let s13 := alloc.vec.Vec.deref steps
  let e5 ← boolean.forms.shifted s12 s13
  let e6 ← e.E.Insts.CoreOpsArithMulEE.mul s0 e5
  let e7 ← e.E.Insts.CoreOpsArithAddEE.add e6 outputs
  let e8 ← e.E.Insts.CoreOpsArithMulEE.mul e4 e7
  let s14 := alloc.vec.Vec.deref self.zt
  let s15 := alloc.vec.Vec.deref steps
  let e9 ← boolean.forms.shifted s14 s15
  let e10 ← e.E.Insts.CoreOpsArithMulEE.mul s11 e9
  e.E.Insts.CoreOpsArithAddEE.add e8 e10

/-- [aggregate_flat_verify_registered::boolean::forms::{aggregate_flat_verify_registered::boolean::forms::Drawn}::kr]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.forms.Drawn.kr_loop.body
  (self : boolean.forms.Drawn) (iter : core.ops.range.Range Std.Usize)
  (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E)
    (boolean.forms.Drawn × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, sum))
  | some j =>
    let s := alloc.vec.Vec.deref self.rt
    let e1 ← boolean.forms.over_units s j
    let s1 := alloc.vec.Vec.deref self.lag
    let i ← Array.index_usize boolean.fixed.RC j
    let e2 ← boolean.forms.subset s1 i
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e3
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::forms::{aggregate_flat_verify_registered::boolean::forms::Drawn}::kr]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.forms.Drawn.kr_loop
  (iter : core.ops.range.Range Std.Usize) (self : boolean.forms.Drawn)
  (sum : e.E) :
  Result (boolean.forms.Drawn × e.E)
  := do
  loop
    (fun (iter1, sum1) => boolean.forms.Drawn.kr_loop.body self iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::forms::{aggregate_flat_verify_registered::boolean::forms::Drawn}::kr]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.Drawn.kr (self : boolean.forms.Drawn) : Result e.E := do
  let (self1, sum) ←
    boolean.forms.Drawn.kr_loop
      { start := 0#usize, «end» := boolean.fixed.ROUNDS } self e.E.ZERO
  let e1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) self1.al
      4#usize
  let i ← Array.index_usize boolean.fixed.WO 0#usize
  let e2 ← e.E.mul_k sum i
  e.E.Insts.CoreOpsArithMulEE.mul e1 e2

/-- [aggregate_flat_verify_registered::boolean::forms::{aggregate_flat_verify_registered::boolean::forms::Drawn}::generic]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.Drawn.generic
  (self : boolean.forms.Drawn) (index : Slice e.E) : Result e.E := do
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) index { «end» := 3#usize }
  let sel ← e.eq_table s
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
      e.E) index { start := 3#usize, «end» := 7#usize }
  let yb ← e.eq_table s1
  let s2 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) index
      { start := 7#usize }
  let slot ← e.eq_table s2
  let e1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) self.al
      4#usize
  let e2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) sel 2#usize
  let e3 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) sel 5#usize
  let e4 ← e.E.mul_k e3 boolean.fixed.ALPHA
  let e5 ← e.E.Insts.CoreOpsArithAddEE.add e2 e4
  let w0 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e5
  let e6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) self.al
      0#usize
  let e7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) sel 0#usize
  let e8 ← e.E.Insts.CoreOpsArithMulEE.mul e6 e7
  let e9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) self.al
      1#usize
  let e10 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) sel 1#usize
  let e11 ← e.E.Insts.CoreOpsArithMulEE.mul e9 e10
  let e12 ← e.E.Insts.CoreOpsArithAddEE.add e8 e11
  let e13 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) self.al
      2#usize
  let e14 ← e.E.mul_k e13 boolean.fixed.ALPHA
  let e15 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) sel 3#usize
  let e16 ← e.E.Insts.CoreOpsArithMulEE.mul e14 e15
  let e17 ← e.E.Insts.CoreOpsArithAddEE.add e12 e16
  let e18 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) self.al
      3#usize
  let e19 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) sel 4#usize
  let e20 ← e.E.Insts.CoreOpsArithMulEE.mul e18 e19
  let w1 ← e.E.Insts.CoreOpsArithAddEE.add e17 e20
  let s3 := alloc.vec.Vec.deref yb
  let y0 ← boolean.forms.zk_high s3
  let s4 := alloc.vec.Vec.deref yb
  let s5 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice e.E)
      self.zy { start := 16#usize }
  let y1 ← e.plain.dot s4 s5
  let e21 ← e.E.Insts.CoreOpsArithMulEE.mul w0 y0
  let s6 := alloc.vec.Vec.deref slot
  let s7 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      self.rt { «end» := 64#usize }
  let e22 ← e.plain.dot s6 s7
  let e23 ← e.E.Insts.CoreOpsArithMulEE.mul e21 e22
  let e24 ← e.E.Insts.CoreOpsArithMulEE.mul w1 y1
  let s8 := alloc.vec.Vec.deref slot
  let s9 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      self.zt { «end» := 64#usize }
  let e25 ← e.plain.dot s8 s9
  let e26 ← e.E.Insts.CoreOpsArithMulEE.mul e24 e25
  e.E.Insts.CoreOpsArithAddEE.add e23 e26

/-- [aggregate_flat_verify_registered::boolean::forms::{aggregate_flat_verify_registered::boolean::forms::Drawn}::wrow]:
    Source: 'aggregate/flat-verify/src/boolean/forms.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.forms.Drawn.wrow
  (self : boolean.forms.Drawn) (row : Slice e.E) : Result e.E := do
  let c ← Slice.index_usize row 6#usize
  let index ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) row
      { start := 7#usize }
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) row { «end» := 6#usize }
  let s1 := alloc.vec.Vec.deref self.lag
  let r ← boolean.plain.correlate s s1
  let s2 := alloc.vec.Vec.deref self.wb1
  let s3 := alloc.vec.Vec.deref r
  let s4 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) index { «end» := 5#usize }
  let v ← e.eq_table s4
  let s5 := alloc.vec.Vec.deref v
  let (s0, s11) ← boolean.forms.by_side s2 s3 s5
  let s6 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) index
      { start := 5#usize }
  let s7 := alloc.vec.Vec.deref self.rt
  let s8 := alloc.vec.Vec.deref self.zt
  let (b0, b1) ← boolean.forms.first_steps s6 s7 s8
  let e1 ← e.E.plus_one c
  let e2 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) r 0#usize
  let e3 ← boolean.forms.Drawn.generic self index
  let e4 ← e.E.Insts.CoreOpsArithMulEE.mul e2 e3
  let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e4
  let e6 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) self.al
      4#usize
  let e7 ← e.E.Insts.CoreOpsArithMulEE.mul e6 s0
  let e8 ← e.E.Insts.CoreOpsArithMulEE.mul e7 b0
  let e9 ← e.E.Insts.CoreOpsArithMulEE.mul s11 b1
  let e10 ← e.E.Insts.CoreOpsArithAddEE.add e8 e9
  let e11 ← e.E.Insts.CoreOpsArithMulEE.mul c e10
  e.E.Insts.CoreOpsArithAddEE.add e5 e11

end aggregate_flat_verify_registered
