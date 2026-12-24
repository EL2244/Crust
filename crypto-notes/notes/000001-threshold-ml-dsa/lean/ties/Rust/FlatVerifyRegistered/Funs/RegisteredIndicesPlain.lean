-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.Fp
import Rust.FlatVerifyRegistered.Funs.Fq
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::registered::indices::plain::digest]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/indices/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.indices.plain.digest_loop.body
  (indices : Slice Std.Usize) (of_slots : alloc.vec.Vec fp.Fp)
  (of_indices : alloc.vec.Vec fp.Fp) (iter : core.ops.range.Range Std.Usize)
  (sum : fp.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fp.Fp) fp.Fp)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.Fp)
        of_slots j
    let i ← Slice.index_usize indices j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fp.Fp)
        of_indices i
    let f2 ← fp.Fp.Insts.CoreOpsArithMulFpFp.mul f f1
    let sum1 ← fp.Fp.Insts.CoreOpsArithAddFpFp.add sum f2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::indices::plain::digest]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/indices/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.indices.plain.digest_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.Usize)
  (of_slots : alloc.vec.Vec fp.Fp) (of_indices : alloc.vec.Vec fp.Fp)
  (sum : fp.Fp) :
  Result fp.Fp
  := do
  loop
    (fun (iter1, sum1) => registered.indices.plain.digest_loop.body indices
      of_slots of_indices iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::indices::plain::digest]:
    Source: 'aggregate/flat-verify/src/registered/indices/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.indices.plain.digest
  (slot : Slice fp.Fp) (index : Slice fp.Fp) (indices : Slice Std.Usize) :
  Result fp.Fp
  := do
  let of_slots ← fp.eq_table slot
  let of_indices ← fp.eq_table index
  let i := Slice.len indices
  registered.indices.plain.digest_loop { start := 0#usize, «end» := i } indices
    of_slots of_indices fp.Fp.ZERO

/-- [aggregate_flat_verify_registered::registered::indices::plain::ring]: loop body 0:
    Source: 'aggregate/flat-verify/src/registered/indices/plain.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.registered.indices.plain.ring_loop.body
  (indices : Slice Std.Usize) (of_slots : alloc.vec.Vec fq.F)
  (of_indices : alloc.vec.Vec fq.F) (iter : core.ops.range.Range Std.Usize)
  (sum : fq.F) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × fq.F) fq.F)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some j =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F) of_slots
        j
    let i ← Slice.index_usize indices j
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice fq.F)
        of_indices i
    let f2 ← fq.F.Insts.CoreOpsArithMulFF.mul f f1
    let sum1 ← fq.F.Insts.CoreOpsArithAddFF.add sum f2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::registered::indices::plain::ring]: loop 0:
    Source: 'aggregate/flat-verify/src/registered/indices/plain.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.registered.indices.plain.ring_loop
  (iter : core.ops.range.Range Std.Usize) (indices : Slice Std.Usize)
  (of_slots : alloc.vec.Vec fq.F) (of_indices : alloc.vec.Vec fq.F)
  (sum : fq.F) :
  Result fq.F
  := do
  loop
    (fun (iter1, sum1) => registered.indices.plain.ring_loop.body indices
      of_slots of_indices iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::registered::indices::plain::ring]:
    Source: 'aggregate/flat-verify/src/registered/indices/plain.rs' -/
def _root_.aggregate_flat_verify_registered.registered.indices.plain.ring
  (slot : Slice fq.F) (index : Slice fq.F) (indices : Slice Std.Usize) :
  Result fq.F
  := do
  let of_slots ← fq.eq_table slot
  let of_indices ← fq.eq_table index
  let i := Slice.len indices
  registered.indices.plain.ring_loop { start := 0#usize, «end» := i } indices
    of_slots of_indices fq.F.ZERO

end aggregate_flat_verify_registered
