-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.BooleanFixed
import Rust.FlatVerifyRegistered.Funs.BooleanForms
import Rust.FlatVerifyRegistered.Funs.BooleanPublic
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Lib
import Rust.FlatVerifyRegistered.Funs.Planes
import Rust.FlatVerifyRegistered.Funs.Rounds
import Rust.FlatVerifyRegistered.Funs.TranscriptWhole
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::boolean::GRIND_ZEROCHECK]
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.boolean.GRIND_ZEROCHECK : Std.U32 := 0#u32

/-- [aggregate_flat_verify_registered::boolean::GRIND_SKIP]
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[global_simps, irreducible] def _root_.aggregate_flat_verify_registered.boolean.GRIND_SKIP : Std.U32 := 0#u32

/-- [aggregate_flat_verify_registered::boolean::absorb_link]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.absorb_link_loop.body
  (slot : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (words1 : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done words1)
  | some k =>
    let e1 ← Slice.index_usize slot k
    let s ← lift (Array.to_slice e1)
    let words2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 words1 s
    ok (cont (iter1, words2))

/-- [aggregate_flat_verify_registered::boolean::absorb_link]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.absorb_link_loop
  (iter : core.ops.range.Range Std.Usize) (slot : Slice e.E)
  (words1 : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, words2) => boolean.absorb_link_loop.body slot iter1 words2)
    (iter, words1)

/-- [aggregate_flat_verify_registered::boolean::absorb_link]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.absorb_link
  (tr : transcript.whole.Reader) (base : Std.Usize) (log_len : Std.Usize)
  (value : e.E) (slot : Slice e.E) :
  Result transcript.whole.Reader
  := do
  let i ← lift (UScalar.cast .U64 base)
  let i1 ← lift (UScalar.cast .U64 log_len)
  let s ← lift (Array.to_slice (Array.make 2#usize [ i, i1 ]))
  let s1 ← lift (Array.to_slice value)
  let words1 ← joined core.marker.CopyU64 s s1
  let i2 := Slice.len slot
  let words2 ←
    boolean.absorb_link_loop { start := 0#usize, «end» := i2 } slot words1
  let s2 := alloc.vec.Vec.deref words2
  transcript.whole.Reader.absorb tr s2

/-- [aggregate_flat_verify_registered::boolean::absorb_links]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.absorb_links
  (tr : transcript.whole.Reader) (link1 : link.BitClaim)
  (mu : Option claims.Sample) :
  Result transcript.whole.Reader
  := do
  let s := alloc.vec.Vec.deref link1.slot
  let tr1 ←
    boolean.absorb_link tr boolean.fixed.BLOCK_AT planes.LOG_WORDS link1.value
      s
  match mu with
  | none => ok tr1
  | some mu1 =>
    let s1 := alloc.vec.Vec.deref mu1.slot
    let i ← boolean.fixed.MU_AT
    boolean.absorb_link tr1 i boolean.fixed.MU_LOG_WORDS mu1.value s1

/-- [aggregate_flat_verify_registered::boolean::carry]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.carry
  (list : alloc.vec.Vec boolean.Carried) (claim : Option claims.Sample) :
  Result (alloc.vec.Vec boolean.Carried)
  := do
  match claim with
  | none => ok list
  | some c =>
    let v ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone c.slot
    alloc.vec.Vec.push list ({ slot := v, value := c.value } : boolean.Carried)

/-- [aggregate_flat_verify_registered::boolean::carried]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.carried
  (link1 : link.BitClaim) (mu : Option claims.Sample)
  (sample : Option claims.Sample) :
  Result (alloc.vec.Vec boolean.Carried)
  := do
  let v ← alloc.vec.CloneVec.clone e.E.Insts.CoreCloneClone link1.slot
  let list ←
    alloc.vec.Vec.push (alloc.vec.Vec.new boolean.Carried)
      ({ slot := v, value := link1.value } : boolean.Carried)
  let list1 ← boolean.carry list mu
  boolean.carry list1 sample

/-- [aggregate_flat_verify_registered::boolean::carried_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.carried_sum_loop.body
  (list : Slice boolean.Carried) (ub : Slice e.E)
  (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let e1 ← Slice.index_usize ub c
    let c1 ← Slice.index_usize list c
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul e1 c1.value
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e2
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::carried_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.carried_sum_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice boolean.Carried)
  (ub : Slice e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => boolean.carried_sum_loop.body list ub iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::carried_sum]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.carried_sum
  (list : Slice boolean.Carried) (ub : Slice e.E) : Result e.E := do
  let i := Slice.len list
  boolean.carried_sum_loop { start := 0#usize, «end» := i } list ub e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::moved_sum]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.moved_sum_loop.body
  (list : Slice boolean.Carried) (ub : Slice e.E) (zo : Slice e.E)
  (moved : Slice e.E) (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some c =>
    let e1 ← Slice.index_usize ub c
    let c1 ← Slice.index_usize list c
    let s := alloc.vec.Vec.deref c1.slot
    let e2 ← e.eq_eval s zo
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
    let e4 ← Slice.index_usize moved c
    let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e3 e4
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e5
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::boolean::moved_sum]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.moved_sum_loop
  (iter : core.ops.range.Range Std.Usize) (list : Slice boolean.Carried)
  (ub : Slice e.E) (zo : Slice e.E) (moved : Slice e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => boolean.moved_sum_loop.body list ub zo moved iter1
      sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::boolean::moved_sum]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.moved_sum
  (list : Slice boolean.Carried) (ub : Slice e.E) (zo : Slice e.E)
  (moved : Slice e.E) :
  Result e.E
  := do
  let i := Slice.len list
  boolean.moved_sum_loop { start := 0#usize, «end» := i } list ub zo moved
    e.E.ZERO

/-- [aggregate_flat_verify_registered::boolean::slot_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.slot_rounds_loop.body
  (ro : Slice e.E) (n : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (claim : e.E) (sum : e.E)
  (zo : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × e.E × e.E × (alloc.vec.Vec e.E))
    ((core.result.Result (alloc.vec.Vec e.E) Refusal) × transcript.whole.Reader
    × e.E × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok zo, tr, claim, sum))
  | some j =>
    let i ← n - 1#usize
    let k ← i - j
    let (r, tr1) ← transcript.whole.Reader.read_es 4#usize tr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let d0 ← Array.index_usize val 0#usize
      let d1 ← Array.index_usize val 1#usize
      let h0 ← Array.index_usize val 2#usize
      let h2 ← Array.index_usize val 3#usize
      let (x, tr2) ← transcript.whole.Reader.draw_e tr1
      let e1 ← Slice.index_usize ro k
      let e2 ← e.E.Insts.CoreOpsArithMulEE.mul e1 d0
      let e3 ← e.E.Insts.CoreOpsArithAddEE.add d0 d1
      let e4 ← e.E.Insts.CoreOpsArithMulEE.mul x d1
      let e5 ← e.E.Insts.CoreOpsArithAddEE.add e3 e4
      let e6 ← e.E.Insts.CoreOpsArithMulEE.mul x e5
      let e7 ← e.E.Insts.CoreOpsArithAddEE.add e2 e6
      let claim1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign claim e7
      let e8 ← e.E.Insts.CoreOpsArithAddEE.add sum h2
      let e9 ← e.E.Insts.CoreOpsArithMulEE.mul x h2
      let e10 ← e.E.Insts.CoreOpsArithAddEE.add e8 e9
      let e11 ← e.E.Insts.CoreOpsArithMulEE.mul x e10
      let sum1 ← e.E.Insts.CoreOpsArithAddEE.add h0 e11
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice e.E) zo
          k
      let zo1 := index_mut_back x
      ok (cont (iter1, tr2, claim1, sum1, zo1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, claim, sum))

/-- [aggregate_flat_verify_registered::boolean::slot_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.slot_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (ro : Slice e.E) (claim : e.E) (sum : e.E) (n : Std.Usize)
  (zo : alloc.vec.Vec e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E × e.E)
  := do
  loop
    (fun (iter1, tr1, claim1, sum1, zo1) => boolean.slot_rounds_loop.body ro n
      iter1 tr1 claim1 sum1 zo1)
    (iter, tr, claim, sum, zo)

/-- [aggregate_flat_verify_registered::boolean::slot_rounds]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.slot_rounds
  (tr : transcript.whole.Reader) (ro : Slice e.E) (claim : e.E) (sum : e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E × e.E)
  := do
  let n := Slice.len ro
  let zo ← alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO n
  boolean.slot_rounds_loop { start := 0#usize, «end» := n } tr ro claim sum n
    zo

/-- [aggregate_flat_verify_registered::boolean::read_each]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.read_each_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (out : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (alloc.vec.Vec e.E)) ((core.result.Result
    (alloc.vec.Vec e.E) Refusal) × transcript.whole.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out, tr))
  | some _ =>
    let (r, tr1) ← transcript.whole.Reader.read_e tr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, tr1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1))

/-- [aggregate_flat_verify_registered::boolean::read_each]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.read_each_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (out : alloc.vec.Vec e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader)
  := do
  loop
    (fun (iter1, tr1, out1) => boolean.read_each_loop.body iter1 tr1 out1)
    (iter, tr, out)

/-- [aggregate_flat_verify_registered::boolean::read_each]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.read_each
  (tr : transcript.whole.Reader) (n : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader)
  := do
  let out := alloc.vec.Vec.with_capacity e.E n
  boolean.read_each_loop { start := 0#usize, «end» := n } tr out

/-- [aggregate_flat_verify_registered::boolean::row_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.row_rounds_loop.body
  (rt : Slice e.E) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (claim : e.E) (zt : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × e.E × (alloc.vec.Vec e.E)) ((core.result.Result
    (alloc.vec.Vec e.E) Refusal) × transcript.whole.Reader × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok zt, tr, claim))
  | some j =>
    let i ← boolean.fixed.LOG_ROW_SLOTS - 1#usize
    let k ← i - j
    let e1 ← Slice.index_usize rt k
    let (r, tr1, claim1) ← rounds.eq_diff tr e1 claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice e.E) zt
          k
      let zt1 := index_mut_back val
      ok (cont (iter1, tr1, claim1, zt1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, claim1))

/-- [aggregate_flat_verify_registered::boolean::row_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.row_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (rt : Slice e.E) (claim : e.E) (zt : alloc.vec.Vec e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E)
  := do
  loop
    (fun (iter1, tr1, claim1, zt1) => boolean.row_rounds_loop.body rt iter1 tr1
      claim1 zt1)
    (iter, tr, claim, zt)

/-- [aggregate_flat_verify_registered::boolean::row_rounds]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.row_rounds
  (tr : transcript.whole.Reader) (rt : Slice e.E) (claim : e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E)
  := do
  let zt ←
    alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO
      boolean.fixed.LOG_ROW_SLOTS
  boolean.row_rounds_loop
    { start := 0#usize, «end» := boolean.fixed.LOG_ROW_SLOTS } tr rt claim zt

/-- [aggregate_flat_verify_registered::boolean::lane_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.boolean.lane_rounds_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (claim : e.E) (zy : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × e.E × (alloc.vec.Vec e.E)) ((core.result.Result
    (alloc.vec.Vec e.E) Refusal) × transcript.whole.Reader × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok zy, tr, claim))
  | some j =>
    let (r, tr1, claim1) ← rounds.poly 3#usize tr claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← 4#usize - j
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice e.E) zy
          i
      let zy1 := index_mut_back val
      ok (cont (iter1, tr1, claim1, zy1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, claim1))

/-- [aggregate_flat_verify_registered::boolean::lane_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.boolean.lane_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (claim : e.E) (zy : alloc.vec.Vec e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E)
  := do
  loop
    (fun (iter1, tr1, claim1, zy1) => boolean.lane_rounds_loop.body iter1 tr1
      claim1 zy1)
    (iter, tr, claim, zy)

/-- [aggregate_flat_verify_registered::boolean::lane_rounds]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.lane_rounds
  (tr : transcript.whole.Reader) (claim : e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E)
  := do
  let zy ← alloc.vec.from_elem e.E.Insts.CoreCloneClone e.E.ZERO 5#usize
  boolean.lane_rounds_loop { start := 0#usize, «end» := 5#usize } tr claim zy

/-- [aggregate_flat_verify_registered::boolean::middle]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.middle
  (tr : transcript.whole.Reader) (ro : Slice e.E) (rt : Slice e.E) (skip : e.E)
  (list : Slice boolean.Carried) (ub : Slice e.E) :
  Result ((core.result.Result boolean.Middle Refusal) ×
    transcript.whole.Reader)
  := do
  let sum ← boolean.carried_sum list ub
  let (r, tr1, skip1, sum1) ← boolean.slot_rounds tr ro skip sum
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← transcript.whole.Reader.read_e tr1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let skip2 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign skip1 val1
      let i := Slice.len list
      let (r2, tr3) ← boolean.read_each tr2 i
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref val
        let s1 := alloc.vec.Vec.deref val2
        let e1 ← boolean.moved_sum list ub s s1
        let r3 ← need_equal sum1 e1 check.Check.Carried
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r4, tr4, skip3) ← boolean.row_rounds tr3 rt skip2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (r5, tr5, skip4) ← boolean.lane_rounds tr4 skip3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let s2 := alloc.vec.Vec.deref val4
              let lanes1 ← e.eq_table s2
              let (r6, tr6) ← transcript.whole.Reader.read_es 4#usize tr5
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue val5 =>
                let s3 := alloc.vec.Vec.deref lanes1
                let e2 ← boolean.forms.zk_at s3
                let e3 ← Array.index_usize val5 0#usize
                let e4 ← Array.index_usize val5 1#usize
                let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e3 e4
                let e6 ← Array.index_usize val5 2#usize
                let e7 ← Array.index_usize val5 3#usize
                let e8 ← e.E.Insts.CoreOpsArithMulEE.mul e6 e7
                let e9 ← e.E.Insts.CoreOpsArithAddEE.add e5 e8
                let e10 ← e.E.Insts.CoreOpsArithMulEE.mul e2 e9
                let r7 ← need_equal e10 skip4 check.Check.Zerocheck
                let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                match cf7 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok
                    {
                      zo := val,
                      zt := val3,
                      lanes := lanes1,
                      ends := val5,
                      cb := val1,
                      moved := val2
                    }, tr6)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r8 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      boolean.Middle (core.convert.FromSame Refusal) residual
                  ok (r8, tr6)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    boolean.Middle (core.convert.FromSame Refusal) residual
                ok (r7, tr6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  boolean.Middle (core.convert.FromSame Refusal) residual
              ok (r6, tr5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                boolean.Middle (core.convert.FromSame Refusal) residual
            ok (r5, tr4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              boolean.Middle (core.convert.FromSame Refusal) residual
          ok (r4, tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            boolean.Middle (core.convert.FromSame Refusal) residual
        ok (r3, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          boolean.Middle (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        boolean.Middle (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::boolean::inside]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.inside
  (base : Std.Usize) (word : Slice e.E) (pj : Slice e.E) : Result e.E := do
  let len := Slice.len word
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) pj { start := len }
  let i ← base >>> len
  let e1 ← e.eq_at s i
  let s1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) pj { «end» := len }
  let e2 ← e.eq_eval word s1
  e.E.Insts.CoreOpsArithMulEE.mul e1 e2

/-- [aggregate_flat_verify_registered::boolean::known]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.known
  (link1 : link.BitClaim) (mu : Option claims.Sample)
  (sample : Option claims.Sample) (lw : Slice e.E) (a5 : e.E)
  (column : Slice e.E) :
  Result e.E
  := do
  let pj ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) column { «end» := boolean.fixed.LOG_WORDS }
  let ps ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) column
      { start := boolean.fixed.LOG_WORDS }
  let on_mu ←
    match mu with
    | none => ok e.E.ZERO
    | some mu1 =>
      do
      let e1 ← Slice.index_usize lw 1#usize
      let s := alloc.vec.Vec.deref mu1.word
      let i ← boolean.fixed.MU_AT
      let e2 ← boolean.inside i s pj
      e.E.Insts.CoreOpsArithMulEE.mul e1 e2
  let on_sample ←
    match sample with
    | none => ok e.E.ZERO
    | some sample1 =>
      do
      let s := alloc.vec.Vec.deref sample1.word
      let e1 ← e.eq_eval s pj
      e.E.Insts.CoreOpsArithMulEE.mul a5 e1
  let e1 ← Slice.index_usize lw 0#usize
  let s := alloc.vec.Vec.deref link1.word
  let e2 ← boolean.inside boolean.fixed.BLOCK_AT s pj
  let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e1 e2
  let s1 := alloc.vec.Vec.deref link1.bit
  let e4 ← e.eq_eval s1 ps
  let e5 ← e.E.Insts.CoreOpsArithMulEE.mul e3 e4
  let e6 ← boolean.forms.word_weight ps
  let e7 ← e.E.Insts.CoreOpsArithAddEE.add on_mu on_sample
  let e8 ← e.E.Insts.CoreOpsArithMulEE.mul e6 e7
  e.E.Insts.CoreOpsArithAddEE.add e5 e8

/-- [aggregate_flat_verify_registered::boolean::links]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.links (mu : Option claims.Sample) : Result Std.Usize := do
  let b := core.option.Option.is_some mu
  if b
  then ok 2#usize
  else ok 1#usize

/-- [aggregate_flat_verify_registered::boolean::linear_claim]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.linear_claim
  (m : boolean.Middle) (al : Slice e.E) (lw : Slice e.E) : Result e.E := do
  let links := Slice.len lw
  let i := alloc.vec.Vec.len m.moved
  let sampled ←
    if links < i
    then
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) 
        m.moved links
    else ok e.E.ZERO
  let e1 ← Array.index_usize m.ends 0#usize
  let e2 ← Array.index_usize m.ends 1#usize
  let e3 ← Array.index_usize m.ends 2#usize
  let e4 ← Array.index_usize m.ends 3#usize
  let s ←
    lift (Array.to_slice
      (Array.make 6#usize [ e1, e2, e3, e4, m.cb, sampled ]))
  let e5 ← e.plain.dot al s
  let s1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice e.E)
      m.moved { «end» := links }
  let e6 ← e.plain.dot lw s1
  e.E.Insts.CoreOpsArithAddEE.add e5 e6

/-- [aggregate_flat_verify_registered::boolean::ending]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.ending
  (tr : transcript.whole.Reader) (d : boolean.forms.Drawn) (column : Slice e.E)
  (left : e.E) (t : (e.E × e.E × e.E))
  (message : Option (Array Std.U64 27#usize)) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader)
  := do
  let (v, weight, sel) := t
  let e0 ← e.eq_at column 0#usize
  let e1 ← boolean.forms.Drawn.rr d column
  let e2 ← e.E.Insts.CoreOpsArithAddEE.add e1 weight
  let e3 ← e.E.Insts.CoreOpsArithMulEE.mul e2 v
  let e4 ← e.E.Insts.CoreOpsArithAddEE.add left e3
  let e5 ← e.E.Insts.CoreOpsArithMulEE.mul sel e0
  let e6 ← boolean.forms.Drawn.kr d
  let e7 ← e.E.Insts.CoreOpsArithMulEE.mul e5 e6
  let claim ← e.E.Insts.CoreOpsArithAddEE.add e4 e7
  let i ← 7#usize + boolean.fixed.LOG_INDEX
  let (r, tr1, claim1) ← rounds.plains tr i claim
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← transcript.whole.Reader.read_es 2#usize tr1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let tv ← Array.index_usize val1 0#usize
      let kv ← Array.index_usize val1 1#usize
      let s := alloc.vec.Vec.deref val
      let e8 ← boolean.public.value message s
      let constants ← e.E.Insts.CoreOpsArithAddEE.add kv e8
      let s1 := alloc.vec.Vec.deref val
      let e9 ← boolean.forms.Drawn.wrow d s1
      let e10 ← e.E.Insts.CoreOpsArithMulEE.mul v tv
      let e11 ← e.E.Insts.CoreOpsArithMulEE.mul sel constants
      let e12 ← e.E.Insts.CoreOpsArithMulEE.mul e0 e11
      let e13 ← e.E.Insts.CoreOpsArithAddEE.add e10 e12
      let e14 ← e.E.Insts.CoreOpsArithMulEE.mul e9 e13
      let r2 ← need_equal e14 claim1 check.Check.Closing
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (lambda, tr3) ← transcript.whole.Reader.draw_e tr2
        let e15 ← e.E.plus_one lambda
        let e16 ← e.E.Insts.CoreOpsArithMulEE.mul e15 tv
        let e17 ← e.E.Insts.CoreOpsArithMulEE.mul lambda e0
        let e18 ← e.E.Insts.CoreOpsArithMulEE.mul e17 kv
        let value ← e.E.Insts.CoreOpsArithAddEE.add e16 e18
        let b := core.option.Option.is_some message
        let s2 := alloc.vec.Vec.deref val
        let e19 ← boolean.public.pinned b s2 column lambda
        let r3 ← need_equal e19 value check.Check.SlotTable
        ok (r3, tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame Refusal) residual
        ok (r3, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::boolean::closing]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.closing
  (tr : transcript.whole.Reader) (s : Std.Usize) (lag : alloc.vec.Vec e.E)
  (rt : Slice e.E) (m : boolean.Middle) (link1 : link.BitClaim)
  (mu : Option claims.Sample) (sample : Option claims.Sample)
  (message : Option (Array Std.U64 27#usize)) :
  Result ((core.result.Result claims.Claim Refusal) × transcript.whole.Reader)
  := do
  let (al, tr1) ← transcript.whole.Reader.draw_es tr 6#usize
  let i ← boolean.links mu
  let (lw, tr2) ← transcript.whole.Reader.draw_es tr1 i
  let s1 := alloc.vec.Vec.deref al
  let s2 := alloc.vec.Vec.deref lw
  let claim ← boolean.linear_claim m s1 s2
  let i1 ← boolean.fixed.LOG_WORDS + 6#usize
  let (r, tr3, claim1) ← rounds.plains tr2 i1 claim
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr4) ← transcript.whole.Reader.read_e tr3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s3 := alloc.vec.Vec.deref lw
      let e1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) al
          5#usize
      let s4 := alloc.vec.Vec.deref val
      let weight ← boolean.known link1 mu sample s3 e1 s4
      let s5 := alloc.vec.Vec.deref m.zt
      let d ← boolean.forms.Drawn.new lag al rt s5 m.lanes
      let s6 := alloc.vec.Vec.deref val
      let s7 := alloc.vec.Vec.deref m.zo
      let e2 ← boolean.forms.in_use s7 s
      let (r2, tr5) ← boolean.ending tr4 d s6 claim1 (val1, weight, e2) message
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s8 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
            e.E) val { start := boolean.fixed.LOG_WORDS }
        let v ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone s8
        let s9 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            e.E) val { «end» := boolean.fixed.LOG_WORDS }
        let v1 ← alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone s9
        ok (core.result.Result.Ok
          {
            slot := m.zo,
            word := v1,
            bits := (claims.BitWeights.Eq v),
            value := val1
          }, tr5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            claims.Claim (core.convert.FromSame Refusal) residual
        ok (r3, tr5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          claims.Claim (core.convert.FromSame Refusal) residual
      ok (r2, tr4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        claims.Claim (core.convert.FromSame Refusal) residual
    ok (r1, tr3)

/-- [aggregate_flat_verify_registered::boolean::half]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.half
  (tr : transcript.whole.Reader) (n : Std.Usize) (s : Std.Usize)
  (link1 : link.BitClaim) (mu : Option claims.Sample)
  (sample : Option claims.Sample) (message : Option (Array Std.U64 27#usize)) :
  Result ((core.result.Result claims.Claim Refusal) × transcript.whole.Reader)
  := do
  let tr1 ← boolean.absorb_links tr link1 mu
  let (r, tr2) ←
    transcript.whole.Reader.grind_subfield tr1 boolean.GRIND_ZEROCHECK
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (ro, tr3) ← transcript.whole.Reader.draw_es tr2 n
    let e1 ← e.E.from_k boolean.fixed.R0
    let s1 ← lift (Array.to_slice (Array.make 1#usize [ e1 ]))
    let i ← boolean.fixed.LOG_ROW_SLOTS - 1#usize
    let (v, tr4) ← transcript.whole.Reader.draw_es tr3 i
    let s2 := alloc.vec.Vec.deref v
    let rt ← joined e.E.Insts.CoreMarkerCopy s1 s2
    let (r1, tr5) ← transcript.whole.Reader.read_list tr4 63#usize
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r2, tr6) ←
        transcript.whole.Reader.grind_subfield tr5 boolean.GRIND_SKIP
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (e2, tr7) ← transcript.whole.Reader.draw_e tr6
        let «at» ← boolean.forms.subspace_values e2
        let list ← boolean.carried link1 mu sample
        let i1 := alloc.vec.Vec.len list
        let (ub, tr8) ← transcript.whole.Reader.draw_es tr7 i1
        let s3 := alloc.vec.Vec.deref ro
        let s4 := alloc.vec.Vec.deref rt
        let e3 ← boolean.forms.skip_value val «at»
        let s5 := alloc.vec.Vec.deref list
        let s6 := alloc.vec.Vec.deref ub
        let (r3, tr9) ← boolean.middle tr8 s3 s4 e3 s5 s6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let v1 ← boolean.forms.lagrange «at»
          let s7 := alloc.vec.Vec.deref rt
          boolean.closing tr9 s v1 s7 val1 link1 mu sample message
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              claims.Claim (core.convert.FromSame Refusal) residual
          ok (r4, tr9)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            claims.Claim (core.convert.FromSame Refusal) residual
        ok (r3, tr6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          claims.Claim (core.convert.FromSame Refusal) residual
      ok (r2, tr5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        claims.Claim (core.convert.FromSame Refusal) residual
    ok (r1, tr2)

/-- [aggregate_flat_verify_registered::boolean::verify_registered]:
    Source: 'aggregate/flat-verify/src/boolean.rs' -/
def _root_.aggregate_flat_verify_registered.boolean.verify_registered
  (tr : transcript.whole.Reader) (n : Std.Usize) (s : Std.Usize)
  («public» : Array Std.U64 27#usize) (link1 : link.BitClaim)
  (sample : claims.Sample) :
  Result ((core.result.Result claims.Claim Refusal) × transcript.whole.Reader)
  := do
  boolean.half tr n s link1 none (some sample) (some «public»)

end aggregate_flat_verify_registered
