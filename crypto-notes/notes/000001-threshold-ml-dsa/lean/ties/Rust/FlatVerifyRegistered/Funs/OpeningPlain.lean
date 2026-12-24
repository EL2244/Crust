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

/-- [aggregate_flat_verify_registered::opening::plain::TERMS]
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.opening.plain.TERMS : Std.Usize := 64#usize

/-- [aggregate_flat_verify_registered::opening::plain::square_each]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.square_each_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : Slice e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice e.E)) (Slice
    e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let e1 ← Slice.index_usize s i
    let e2 ← e.E.sq e1
    let s1 ← Slice.update s i e2
    ok (cont (iter1, s1))

/-- [aggregate_flat_verify_registered::opening::plain::square_each]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.square_each_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice e.E) :
  Result (Slice e.E)
  := do
  loop
    (fun (iter1, s1) => opening.plain.square_each_loop.body iter1 s1)
    (iter, s)

/-- [aggregate_flat_verify_registered::opening::plain::square_each]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
def _root_.aggregate_flat_verify_registered.opening.plain.square_each (s : Slice e.E) : Result (Slice e.E) := do
  let i := Slice.len s
  opening.plain.square_each_loop { start := 0#usize, «end» := i } s

/-- [aggregate_flat_verify_registered::opening::plain::scales]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.scales_loop.body
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) (xi : e.E)
  (step : Array e.E 2#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    e.E × (Array e.E 2#usize)) (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let out1 ← alloc.vec.Vec.push out xi
    let i1 ← i / 32#usize
    let e1 ← Array.index_usize step i1
    let xi1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign xi e1
    let e2 ← Array.index_usize step 0#usize
    let e3 ← e.E.sq e2
    let e4 ← Array.index_usize step 1#usize
    let e5 ← e.E.sq e4
    ok (cont (iter1, out1, xi1, Array.make 2#usize [ e3, e5 ]))

/-- [aggregate_flat_verify_registered::opening::plain::scales]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.scales_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) (xi : e.E)
  (step : Array e.E 2#usize) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1, xi1, step1) => opening.plain.scales_loop.body iter1 out1
      xi1 step1)
    (iter, out, xi, step)

/-- [aggregate_flat_verify_registered::opening::plain::scales]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
def _root_.aggregate_flat_verify_registered.opening.plain.scales
  (switch : Array e.E 2#usize) : Result (alloc.vec.Vec e.E) := do
  let xi ← e.E.ONE
  opening.plain.scales_loop { start := 0#usize, «end» := opening.plain.TERMS }
    (alloc.vec.Vec.new e.E) xi switch

/-- [aggregate_flat_verify_registered::opening::plain::packed]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.packed_loop.body
  (s : Slice e.E) (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let e1 ← e.E.mul_k sum 2#u64
    let i := Slice.len s
    let i1 ← i - 1#usize
    let i2 ← i1 - j
    let e2 ← Slice.index_usize s i2
    let sum1 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::opening::plain::packed]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.packed_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => opening.plain.packed_loop.body s iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::opening::plain::packed]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
def _root_.aggregate_flat_verify_registered.opening.plain.packed (s : Slice e.E) : Result e.E := do
  let i := Slice.len s
  opening.plain.packed_loop { start := 0#usize, «end» := i } s e.E.ZERO

/-- [aggregate_flat_verify_registered::opening::plain::switch_claim]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.switch_claim_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec e.E)
  (sums : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    (alloc.vec.Vec e.E)) (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some _ =>
    let s1 := alloc.vec.Vec.deref s
    let e1 ← opening.plain.packed s1
    let sums1 ← alloc.vec.Vec.push sums e1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s)
    let s3 ← opening.plain.square_each s2
    let s4 := deref_mut_back s3
    ok (cont (iter1, s4, sums1))

/-- [aggregate_flat_verify_registered::opening::plain::switch_claim]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.switch_claim_loop
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec e.E)
  (sums : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, s1, sums1) => opening.plain.switch_claim_loop.body iter1 s1
      sums1)
    (iter, s, sums)

/-- [aggregate_flat_verify_registered::opening::plain::switch_claim]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
def _root_.aggregate_flat_verify_registered.opening.plain.switch_claim
  (switch : Array e.E 2#usize) (slices : Slice e.E) : Result e.E := do
  let s ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone slices
  let sums ←
    opening.plain.switch_claim_loop
      { start := 0#usize, «end» := opening.plain.TERMS } s (alloc.vec.Vec.new
      e.E)
  let v ← opening.plain.scales switch
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref sums
  e.plain.dot s1 s2

/-- [aggregate_flat_verify_registered::opening::plain::switch_weight]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.switch_weight_loop.body
  (p : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (rho : alloc.vec.Vec e.E) (terms : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E) ×
    (alloc.vec.Vec e.E)) (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done terms)
  | some _ =>
    let s := alloc.vec.Vec.deref rho
    let e1 ← e.eq_eval s p
    let terms1 ← alloc.vec.Vec.push terms e1
    let (s1, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rho)
    let s2 ← opening.plain.square_each s1
    let rho1 := deref_mut_back s2
    ok (cont (iter1, rho1, terms1))

/-- [aggregate_flat_verify_registered::opening::plain::switch_weight]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.switch_weight_loop
  (iter : core.ops.range.Range Std.Usize) (p : Slice e.E)
  (rho : alloc.vec.Vec e.E) (terms : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, rho1, terms1) => opening.plain.switch_weight_loop.body p iter1
      rho1 terms1)
    (iter, rho, terms)

/-- [aggregate_flat_verify_registered::opening::plain::switch_weight]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
def _root_.aggregate_flat_verify_registered.opening.plain.switch_weight
  (switch : Array e.E 2#usize) (rho : Slice e.E) (p : Slice e.E) :
  Result e.E
  := do
  let rho1 ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone rho
  let terms ←
    opening.plain.switch_weight_loop
      { start := 0#usize, «end» := opening.plain.TERMS } p rho1
      (alloc.vec.Vec.new e.E)
  let v ← opening.plain.scales switch
  let s := alloc.vec.Vec.deref v
  let s1 := alloc.vec.Vec.deref terms
  e.plain.dot s s1

/-- [aggregate_flat_verify_registered::opening::plain::fold_row]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.fold_row_loop.body
  (rows : Slice Std.U64) («at» : Std.Usize) (weights1 : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some k =>
    let e1 ← Slice.index_usize weights1 k
    let i ← «at» + k
    let i1 ← Slice.index_usize rows i
    let e2 ← e.E.mul_k e1 i1
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::opening::plain::fold_row]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.fold_row_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U64)
  («at» : Std.Usize) (weights1 : Slice e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => opening.plain.fold_row_loop.body rows «at» weights1
      iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::opening::plain::fold_row]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
def _root_.aggregate_flat_verify_registered.opening.plain.fold_row
  (rows : Slice Std.U64) («at» : Std.Usize) (weights1 : Slice e.E) :
  Result e.E
  := do
  let i := Slice.len weights1
  opening.plain.fold_row_loop { start := 0#usize, «end» := i } rows «at»
    weights1 e.E.ZERO

/-- [aggregate_flat_verify_registered::opening::plain::fold_words]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.fold_words_loop.body
  (rows : Slice Std.U64) (weights1 : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 := Slice.len weights1
    let i2 ← i1 * i
    let e1 ← opening.plain.fold_row rows i2 weights1
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::opening::plain::fold_words]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.fold_words_loop
  (iter : core.ops.range.Range Std.Usize) (rows : Slice Std.U64)
  (weights1 : Slice e.E) (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => opening.plain.fold_words_loop.body rows weights1
      iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::opening::plain::fold_words]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.opening.plain.fold_words
  (rows : Slice Std.U64) (count : Std.Usize) (weights1 : Slice e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  opening.plain.fold_words_loop { start := 0#usize, «end» := count } rows
    weights1 (alloc.vec.Vec.new e.E)

/-- [aggregate_flat_verify_registered::opening::plain::row_weight]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.row_weight_loop.body
  (x : Std.U32) (point : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (product : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done product)
  | some b =>
    let e1 ← Slice.index_usize point b
    let e2 ← e.E.plus_one e1
    let e3 ← Slice.index_usize point b
    let i ← lift (UScalar.cast .U64 x)
    let i1 ← i >>> b
    let i2 ← e.cantor_point i1
    let e4 ← e.E.mul_k e3 i2
    let e5 ← e.E.Insts.CoreOpsArithAddEE.add e2 e4
    let product1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign product e5
    ok (cont (iter1, product1))

/-- [aggregate_flat_verify_registered::opening::plain::row_weight]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.row_weight_loop
  (iter : core.ops.range.Range Std.Usize) (x : Std.U32) (point : Slice e.E)
  (product : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, product1) => opening.plain.row_weight_loop.body x point iter1
      product1)
    (iter, product)

/-- [aggregate_flat_verify_registered::opening::plain::row_weight]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
def _root_.aggregate_flat_verify_registered.opening.plain.row_weight
  (x : Std.U32) (point : Slice e.E) : Result e.E := do
  let product ← e.E.ONE
  let i := Slice.len point
  opening.plain.row_weight_loop { start := 0#usize, «end» := i } x point
    product

/-- [aggregate_flat_verify_registered::opening::plain::row_weights]: loop body 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.opening.plain.row_weights_loop.body
  (positions : Slice Std.U32) (point : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec e.E))
    (alloc.vec.Vec e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some q =>
    let i ← Slice.index_usize positions q
    let e1 ← opening.plain.row_weight i point
    let out1 ← alloc.vec.Vec.push out e1
    ok (cont (iter1, out1))

/-- [aggregate_flat_verify_registered::opening::plain::row_weights]: loop 0:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.opening.plain.row_weights_loop
  (iter : core.ops.range.Range Std.Usize) (positions : Slice Std.U32)
  (point : Slice e.E) (out : alloc.vec.Vec e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  loop
    (fun (iter1, out1) => opening.plain.row_weights_loop.body positions point
      iter1 out1)
    (iter, out)

/-- [aggregate_flat_verify_registered::opening::plain::row_weights]:
    Source: 'aggregate/flat-verify/src/opening/plain.rs' -/
def _root_.aggregate_flat_verify_registered.opening.plain.row_weights
  (positions : Slice Std.U32) (point : Slice e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  let i := Slice.len positions
  opening.plain.row_weights_loop { start := 0#usize, «end» := i } positions
    point (alloc.vec.Vec.new e.E)

end aggregate_flat_verify_registered
