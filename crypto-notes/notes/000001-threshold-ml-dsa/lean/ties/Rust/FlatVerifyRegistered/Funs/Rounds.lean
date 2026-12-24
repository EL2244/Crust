-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.TranscriptWhole
import Rust.FlatVerifyRegistered.Models.Ext
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_flat_verify_registered

variable [X : aggregate_flat_verify_registered.Ext]

/-- [aggregate_flat_verify_registered::rounds::eq_diff]:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.rounds.eq_diff
  (tr : transcript.whole.Reader) (t : e.E) (claim : e.E) :
  Result ((core.result.Result e.E Refusal) × transcript.whole.Reader × e.E)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_es 2#usize tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let d0 ← Array.index_usize val 0#usize
    let d1 ← Array.index_usize val 1#usize
    let (r1, tr2) ← transcript.whole.Reader.draw_e tr1
    let e1 ← e.E.Insts.CoreOpsArithMulEE.mul t d0
    let e2 ← e.E.Insts.CoreOpsArithAddEE.add d0 d1
    let e3 ← e.E.Insts.CoreOpsArithMulEE.mul r1 d1
    let e4 ← e.E.Insts.CoreOpsArithAddEE.add e2 e3
    let e5 ← e.E.Insts.CoreOpsArithMulEE.mul r1 e4
    let e6 ← e.E.Insts.CoreOpsArithAddEE.add e1 e5
    let claim1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign claim e6
    ok (core.result.Result.Ok r1, tr2, claim1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        e.E (core.convert.FromSame Refusal) residual
    ok (r1, tr1, claim)

/-- [aggregate_flat_verify_registered::rounds::horner]: loop body 0:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.rounds.horner_loop.body
  (m : Slice e.E) (r : e.E) (n : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (value : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done value)
  | some j =>
    let e1 ← e.E.Insts.CoreOpsArithMulEE.mul value r
    let i ← n - 1#usize
    let i1 ← i - j
    let e2 ← Slice.index_usize m i1
    let value1 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    ok (cont (iter1, value1))

/-- [aggregate_flat_verify_registered::rounds::horner]: loop 0:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.rounds.horner_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice e.E) (r : e.E)
  (n : Std.Usize) (value : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, value1) => rounds.horner_loop.body m r n iter1 value1)
    (iter, value)

/-- [aggregate_flat_verify_registered::rounds::horner]:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.rounds.horner (m : Slice e.E) (r : e.E) : Result e.E := do
  let n := Slice.len m
  rounds.horner_loop { start := 0#usize, «end» := n } m r n e.E.ZERO

/-- [aggregate_flat_verify_registered::rounds::total]: loop body 0:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.rounds.total_loop.body
  (m : Slice e.E) (iter : core.ops.range.Range Std.Usize) (sum : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let e1 ← Slice.index_usize m i
    let sum1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign sum e1
    ok (cont (iter1, sum1))

/-- [aggregate_flat_verify_registered::rounds::total]: loop 0:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.rounds.total_loop
  (iter : core.ops.range.Range Std.Usize) (m : Slice e.E) (sum : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, sum1) => rounds.total_loop.body m iter1 sum1)
    (iter, sum)

/-- [aggregate_flat_verify_registered::rounds::total]:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.rounds.total (m : Slice e.E) : Result e.E := do
  let i := Slice.len m
  rounds.total_loop { start := 0#usize, «end» := i } m e.E.ZERO

/-- [aggregate_flat_verify_registered::rounds::poly]:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.rounds.poly
  (D : Std.Usize) (tr : transcript.whole.Reader) (claim : e.E) :
  Result ((core.result.Result e.E Refusal) × transcript.whole.Reader × e.E)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_es D tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← transcript.whole.Reader.draw_e tr1
    let high ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice e.E)) val
        { start := 1#usize }
    let e1 ← Array.index_usize val 0#usize
    let e2 ← rounds.total high
    let e3 ← e.E.Insts.CoreOpsArithAddEE.add claim e2
    let e4 ← rounds.horner high r1
    let e5 ← e.E.Insts.CoreOpsArithMulEE.mul r1 e4
    let e6 ← e.E.Insts.CoreOpsArithAddEE.add e3 e5
    let e7 ← e.E.Insts.CoreOpsArithMulEE.mul r1 e6
    let claim1 ← e.E.Insts.CoreOpsArithAddEE.add e1 e7
    ok (core.result.Result.Ok r1, tr2, claim1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        e.E (core.convert.FromSame Refusal) residual
    ok (r1, tr1, claim)

/-- [aggregate_flat_verify_registered::rounds::plain]:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.rounds.plain
  (tr : transcript.whole.Reader) (claim : e.E) :
  Result ((core.result.Result e.E Refusal) × transcript.whole.Reader × e.E)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_es 2#usize tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let c0 ← Array.index_usize val 0#usize
    let c2 ← Array.index_usize val 1#usize
    let (r1, tr2) ← transcript.whole.Reader.draw_e tr1
    let e1 ← e.E.Insts.CoreOpsArithAddEE.add claim c2
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul r1 c2
    let e3 ← e.E.Insts.CoreOpsArithAddEE.add e1 e2
    let e4 ← e.E.Insts.CoreOpsArithMulEE.mul r1 e3
    let claim1 ← e.E.Insts.CoreOpsArithAddEE.add c0 e4
    ok (core.result.Result.Ok r1, tr2, claim1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        e.E (core.convert.FromSame Refusal) residual
    ok (r1, tr1, claim)

/-- [aggregate_flat_verify_registered::rounds::plains]: loop body 0:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.rounds.plains_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (claim : e.E) (drawn : alloc.vec.Vec e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × e.E × (alloc.vec.Vec e.E)) ((core.result.Result
    (alloc.vec.Vec e.E) Refusal) × transcript.whole.Reader × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok drawn, tr, claim))
  | some _ =>
    let (r, tr1, claim1) ← rounds.plain tr claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let drawn1 ← alloc.vec.Vec.push drawn val
      ok (cont (iter1, tr1, claim1, drawn1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec e.E) (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, claim1))

/-- [aggregate_flat_verify_registered::rounds::plains]: loop 0:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.rounds.plains_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (claim : e.E) (drawn : alloc.vec.Vec e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E)
  := do
  loop
    (fun (iter1, tr1, claim1, drawn1) => rounds.plains_loop.body iter1 tr1
      claim1 drawn1)
    (iter, tr, claim, drawn)

/-- [aggregate_flat_verify_registered::rounds::plains]:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.rounds.plains
  (tr : transcript.whole.Reader) (n : Std.Usize) (claim : e.E) :
  Result ((core.result.Result (alloc.vec.Vec e.E) Refusal) ×
    transcript.whole.Reader × e.E)
  := do
  let drawn := alloc.vec.Vec.with_capacity e.E n
  rounds.plains_loop { start := 0#usize, «end» := n } tr claim drawn

/-- [aggregate_flat_verify_registered::rounds::eq_round]:
    Source: 'aggregate/flat-verify/src/rounds.rs' -/
def _root_.aggregate_flat_verify_registered.rounds.eq_round
  (D : Std.Usize) (tr : transcript.whole.Reader) (t : e.E) (claim : e.E) :
  Result ((core.result.Result e.E Refusal) × transcript.whole.Reader × e.E)
  := do
  let (r, tr1) ← transcript.whole.Reader.read_es D tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← transcript.whole.Reader.draw_e tr1
    let s ← lift (Array.to_slice val)
    let e1 ← rounds.total s
    let e2 ← e.E.Insts.CoreOpsArithMulEE.mul t e1
    let s1 ← lift (Array.to_slice val)
    let e3 ← rounds.horner s1 r1
    let e4 ← e.E.Insts.CoreOpsArithMulEE.mul r1 e3
    let e5 ← e.E.Insts.CoreOpsArithAddEE.add e2 e4
    let claim1 ← e.E.Insts.CoreOpsArithAddAssignE.add_assign claim e5
    ok (core.result.Result.Ok r1, tr2, claim1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        e.E (core.convert.FromSame Refusal) residual
    ok (r1, tr1, claim)

end aggregate_flat_verify_registered
