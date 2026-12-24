-- Written by code/translate.sh from the crate aggregate-flat-verify-registered. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.FlatVerifyRegistered.Types
import Rust.FlatVerifyRegistered.Funs.E
import Rust.FlatVerifyRegistered.Funs.Lib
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

/-- [aggregate_flat_verify_registered::link::tree::product]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.tree.product_loop.body
  (values : Slice e.E) (iter : core.ops.range.Range Std.Usize) (x : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × e.E) e.E)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done x)
  | some i =>
    let e1 ← Slice.index_usize values i
    let x1 ← e.E.Insts.CoreOpsArithMulAssignE.mul_assign x e1
    ok (cont (iter1, x1))

/-- [aggregate_flat_verify_registered::link::tree::product]: loop 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.tree.product_loop
  (iter : core.ops.range.Range Std.Usize) (values : Slice e.E) (x : e.E) :
  Result e.E
  := do
  loop
    (fun (iter1, x1) => link.tree.product_loop.body values iter1 x1)
    (iter, x)

/-- [aggregate_flat_verify_registered::link::tree::product]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.product (values : Slice e.E) : Result e.E := do
  let x ← e.E.ONE
  let i := Slice.len values
  link.tree.product_loop { start := 0#usize, «end» := i } values x

/-- [aggregate_flat_verify_registered::link::tree::eq_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.tree.eq_rounds_loop.body
  (A : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (point : Slice e.E) (claim : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (Slice e.E) × e.E) ((core.result.Result Unit
    Refusal) × transcript.whole.Reader × (Slice e.E) × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), tr, point, claim))
  | some k =>
    let e1 ← Slice.index_usize point k
    let (r, tr1, claim1) ← rounds.eq_round A tr e1 claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ← Slice.update point k val
      ok (cont (iter1, tr1, s, claim1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, point, claim1))

/-- [aggregate_flat_verify_registered::link::tree::eq_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.tree.eq_rounds_loop
  (A : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (point : Slice e.E) (claim : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader × (Slice
    e.E) × e.E)
  := do
  loop
    (fun (iter1, tr1, point1, claim1) => link.tree.eq_rounds_loop.body A iter1
      tr1 point1 claim1)
    (iter, tr, point, claim)

/-- [aggregate_flat_verify_registered::link::tree::eq_rounds]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.eq_rounds
  (A : Std.Usize) (tr : transcript.whole.Reader) (point : Slice e.E)
  (claim : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader × (Slice
    e.E) × e.E)
  := do
  let i := Slice.len point
  link.tree.eq_rounds_loop A { start := 0#usize, «end» := i } tr point claim

/-- [aggregate_flat_verify_registered::link::tree::falling]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.tree.falling_loop.body
  (A : Std.Usize) (high : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (point : Slice e.E) (claim : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (Slice e.E) × e.E) ((core.result.Result Unit
    Refusal) × transcript.whole.Reader × (Slice e.E) × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), tr, point, claim))
  | some j =>
    let i ← high - 1#usize
    let k ← i - j
    let e1 ← Slice.index_usize point k
    let (r, tr1, claim1) ← rounds.eq_round A tr e1 claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ← Slice.update point k val
      ok (cont (iter1, tr1, s, claim1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, point, claim1))

/-- [aggregate_flat_verify_registered::link::tree::falling]: loop 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.tree.falling_loop
  (A : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (tr : transcript.whole.Reader) (point : Slice e.E) (high : Std.Usize)
  (claim : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader × (Slice
    e.E) × e.E)
  := do
  loop
    (fun (iter1, tr1, point1, claim1) => link.tree.falling_loop.body A high
      iter1 tr1 point1 claim1)
    (iter, tr, point, claim)

/-- [aggregate_flat_verify_registered::link::tree::falling]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.falling
  (A : Std.Usize) (tr : transcript.whole.Reader) (point : Slice e.E)
  (low : Std.Usize) (high : Std.Usize) (claim : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader × (Slice
    e.E) × e.E)
  := do
  let i ← high - low
  link.tree.falling_loop A { start := 0#usize, «end» := i } tr point high claim

/-- [aggregate_flat_verify_registered::link::tree::layer]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.layer
  (A : Std.Usize) (tr : transcript.whole.Reader) (c : link.tree.Level) :
  Result ((core.result.Result link.tree.Level Refusal) ×
    transcript.whole.Reader)
  := do
  let (map, tr1) ← transcript.whole.Reader.draw_map tr
  let claim ← transcript.whole.Map.of map c.value
  let rows := alloc.vec.Vec.len c.row
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut c.row)
  let (r, tr2, s1, claim1) ← link.tree.falling A tr1 s 3#usize rows claim
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut c.position)
    let (r1, tr3, s3, claim2) ← link.tree.eq_rounds A tr2 s2 claim1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let row := deref_mut_back s1
      let (s4, deref_mut_back2) ← lift (alloc.vec.Vec.deref_mut row)
      let (r2, tr4, s5, claim3) ←
        link.tree.falling A tr3 s4 0#usize 3#usize claim2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r3, tr5) ← transcript.whole.Reader.read_whole A tr4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i ← A / 2#usize
          let (join, tr6) ← transcript.whole.Reader.draw_es tr5 i
          let s6 ← lift (Array.to_slice val)
          let e1 ← link.tree.product s6
          let e2 ← transcript.whole.Map.of map e1
          let b ← e.E.Insts.CoreCmpPartialEqE.eq e2 claim3
          let r4 ← need b check.Check.Layer
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let row1 := deref_mut_back2 s5
            let s7 := alloc.vec.Vec.deref join
            let position := deref_mut_back1 s3
            let s8 := alloc.vec.Vec.deref position
            let v ← joined e.E.Insts.CoreMarkerCopy s7 s8
            let s9 ← lift (Array.to_slice val)
            let s10 := alloc.vec.Vec.deref join
            let e3 ← e.plain.mle s9 s10
            ok (core.result.Result.Ok
              { row := row1, position := v, value := e3 }, tr6)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                link.tree.Level (core.convert.FromSame Refusal) residual
            ok (r5, tr6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.tree.Level (core.convert.FromSame Refusal) residual
          ok (r4, tr5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.tree.Level (core.convert.FromSame Refusal) residual
        ok (r3, tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.tree.Level (core.convert.FromSame Refusal) residual
      ok (r2, tr3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.tree.Level (core.convert.FromSame Refusal) residual
    ok (r1, tr2)

/-- [aggregate_flat_verify_registered::link::tree::fours]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.tree.fours_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (c : link.tree.Level) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × link.tree.Level) ((core.result.Result
    link.tree.Level Refusal) × transcript.whole.Reader))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok c, tr))
  | some _ =>
    let (r, tr1) ← link.tree.layer 4#usize tr c
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (cont (iter1, tr1, val))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.tree.Level (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1))

/-- [aggregate_flat_verify_registered::link::tree::fours]: loop 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.tree.fours_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (c : link.tree.Level) :
  Result ((core.result.Result link.tree.Level Refusal) ×
    transcript.whole.Reader)
  := do
  loop
    (fun (iter1, tr1, c1) => link.tree.fours_loop.body iter1 tr1 c1)
    (iter, tr, c)

/-- [aggregate_flat_verify_registered::link::tree::fours]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[reducible]
def _root_.aggregate_flat_verify_registered.link.tree.fours
  (tr : transcript.whole.Reader) (count : Std.Usize) (c : link.tree.Level) :
  Result ((core.result.Result link.tree.Level Refusal) ×
    transcript.whole.Reader)
  := do
  link.tree.fours_loop { start := 0#usize, «end» := count } tr c

/-- [aggregate_flat_verify_registered::link::tree::dense]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.dense
  (tr : transcript.whole.Reader) (height : Std.Usize) (c : link.tree.Level) :
  Result ((core.result.Result link.tree.Level Refusal) ×
    transcript.whole.Reader)
  := do
  let i ← height % 2#usize
  if i = 1#usize
  then
    let (r, tr1) ← link.tree.layer 2#usize tr c
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← height / 2#usize
      link.tree.fours tr1 i1 val
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.tree.Level (core.convert.FromSame Refusal) residual
      ok (r1, tr1)
  else let i1 ← height / 2#usize
       link.tree.fours tr i1 c

/-- [aggregate_flat_verify_registered::link::tree::diff_rounds]: loop body 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop_body]
def _root_.aggregate_flat_verify_registered.link.tree.diff_rounds_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (point : Slice e.E) (claim : e.E) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    transcript.whole.Reader × (Slice e.E) × e.E) ((core.result.Result Unit
    Refusal) × transcript.whole.Reader × (Slice e.E) × e.E))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), tr, point, claim))
  | some k =>
    let e1 ← Slice.index_usize point k
    let (r, tr1, claim1) ← rounds.eq_diff tr e1 claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ← Slice.update point k val
      ok (cont (iter1, tr1, s, claim1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame Refusal) residual
      ok (done (r1, tr1, point, claim1))

/-- [aggregate_flat_verify_registered::link::tree::diff_rounds]: loop 0:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
@[rust_loop]
def _root_.aggregate_flat_verify_registered.link.tree.diff_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : transcript.whole.Reader)
  (point : Slice e.E) (claim : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader × (Slice
    e.E) × e.E)
  := do
  loop
    (fun (iter1, tr1, point1, claim1) => link.tree.diff_rounds_loop.body iter1
      tr1 point1 claim1)
    (iter, tr, point, claim)

/-- [aggregate_flat_verify_registered::link::tree::diff_rounds]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.diff_rounds
  (tr : transcript.whole.Reader) (point : Slice e.E) (claim : e.E) :
  Result ((core.result.Result Unit Refusal) × transcript.whole.Reader × (Slice
    e.E) × e.E)
  := do
  let i := Slice.len point
  link.tree.diff_rounds_loop { start := 0#usize, «end» := i } tr point claim

/-- [aggregate_flat_verify_registered::link::tree::in_order]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.in_order
  (row : Slice e.E) (nibble : Slice e.E) (word : Slice e.E) :
  Result (alloc.vec.Vec e.E)
  := do
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) row
      { start := 3#usize }
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) word
      { start := 2#usize }
  let p ← joined e.E.Insts.CoreMarkerCopy s s1
  let p1 ← alloc.vec.Vec.extend_from_slice e.E.Insts.CoreCloneClone p nibble
  let s2 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) word { «end» := 2#usize }
  let p2 ← alloc.vec.Vec.extend_from_slice e.E.Insts.CoreCloneClone p1 s2
  let s3 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      e.E) row { «end» := 3#usize }
  alloc.vec.Vec.extend_from_slice e.E.Insts.CoreCloneClone p2 s3

/-- [aggregate_flat_verify_registered::link::tree::on_bits]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.on_bits
  (tr : transcript.whole.Reader) (rows : Std.Usize) (p : alloc.vec.Vec e.E)
  (claim : e.E) (weight : Array e.E 4#usize) :
  Result ((core.result.Result link.tree.Bits Refusal) ×
    transcript.whole.Reader)
  := do
  let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut p)
  let (r, tr1, s1, claim1) ← link.tree.diff_rounds tr s claim
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, tr2) ← transcript.whole.Reader.read_es 2#usize tr1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let a ← Array.index_usize val 0#usize
      let b ← Array.index_usize val 1#usize
      let (y, tr3) ← transcript.whole.Reader.draw_e tr2
      let e1 ← e.E.Insts.CoreOpsArithMulEE.mul a b
      let b1 ← e.E.Insts.CoreCmpPartialEqE.eq e1 claim1
      let r2 ← need b1 check.Check.UpperLayer
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let e2 ← e.E.Insts.CoreOpsArithAddEE.add a b
        let e3 ← e.E.Insts.CoreOpsArithMulEE.mul y e2
        let claim2 ← e.E.Insts.CoreOpsArithAddEE.add a e3
        let p1 := deref_mut_back s1
        let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut p1)
        let (r3, tr4, s3, claim3) ← link.tree.diff_rounds tr3 s2 claim2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r4, tr5) ← transcript.whole.Reader.read_es 4#usize tr4
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let e4 ← Array.index_usize weight 0#usize
            let e5 ← e.E.plus_one e4
            let e6 ← Array.index_usize weight 0#usize
            let e7 ← Array.index_usize val1 0#usize
            let e8 ← e.E.Insts.CoreOpsArithMulEE.mul e6 e7
            let e9 ← e.E.Insts.CoreOpsArithAddEE.add e5 e8
            let e10 ← Array.index_usize weight 1#usize
            let e11 ← e.E.plus_one e10
            let e12 ← Array.index_usize weight 1#usize
            let e13 ← Array.index_usize val1 1#usize
            let e14 ← e.E.Insts.CoreOpsArithMulEE.mul e12 e13
            let e15 ← e.E.Insts.CoreOpsArithAddEE.add e11 e14
            let low ← e.E.Insts.CoreOpsArithMulEE.mul e9 e15
            let e16 ← Array.index_usize weight 2#usize
            let e17 ← e.E.plus_one e16
            let e18 ← Array.index_usize weight 2#usize
            let e19 ← Array.index_usize val1 2#usize
            let e20 ← e.E.Insts.CoreOpsArithMulEE.mul e18 e19
            let e21 ← e.E.Insts.CoreOpsArithAddEE.add e17 e20
            let e22 ← Array.index_usize weight 3#usize
            let e23 ← e.E.plus_one e22
            let e24 ← Array.index_usize weight 3#usize
            let e25 ← Array.index_usize val1 3#usize
            let e26 ← e.E.Insts.CoreOpsArithMulEE.mul e24 e25
            let e27 ← e.E.Insts.CoreOpsArithAddEE.add e23 e26
            let high ← e.E.Insts.CoreOpsArithMulEE.mul e21 e27
            let e28 ← e.E.Insts.CoreOpsArithAddEE.add low high
            let e29 ← e.E.Insts.CoreOpsArithMulEE.mul y e28
            let e30 ← e.E.Insts.CoreOpsArithAddEE.add claim3 low
            let b2 ← e.E.Insts.CoreCmpPartialEqE.eq e29 e30
            let r5 ← need b2 check.Check.LowerLayer
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let (join, tr6) ← transcript.whole.Reader.draw_es tr5 2#usize
              let g ← rows - 3#usize
              let p2 := deref_mut_back1 s3
              let i := alloc.vec.Vec.len p2
              let m ← i - 9#usize
              let i1 ← m + 6#usize
              let s4 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice e.E) p2
                  { start := i1 }
              let s5 ←
                alloc.vec.Vec.index
                  (core.slice.index.SliceIndexRangeToUsizeSlice e.E) p2
                  { «end» := g }
              let v ← joined e.E.Insts.CoreMarkerCopy s4 s5
              let i2 ← m + 4#usize
              let i3 ← m + 6#usize
              let s6 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  e.E) p2 { start := i2, «end» := i3 }
              let s7 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  e.E) p2 { start := g, «end» := m }
              let v1 ← joined e.E.Insts.CoreMarkerCopy s6 s7
              let s8 := alloc.vec.Vec.deref join
              let i4 ← m + 4#usize
              let s9 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                  e.E) p2 { start := m, «end» := i4 }
              let v2 ← joined e.E.Insts.CoreMarkerCopy s8 s9
              let s10 ← lift (Array.to_slice val1)
              let s11 := alloc.vec.Vec.deref join
              let e31 ← e.plain.mle s10 s11
              ok (core.result.Result.Ok
                { row := v, word := v1, bit := v2, value := e31 }, tr6)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  link.tree.Bits (core.convert.FromSame Refusal) residual
              ok (r6, tr5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                link.tree.Bits (core.convert.FromSame Refusal) residual
            ok (r5, tr5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              link.tree.Bits (core.convert.FromSame Refusal) residual
          ok (r4, tr4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            link.tree.Bits (core.convert.FromSame Refusal) residual
        ok (r3, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          link.tree.Bits (core.convert.FromSame Refusal) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        link.tree.Bits (core.convert.FromSame Refusal) residual
    ok (r1, tr1)

/-- [aggregate_flat_verify_registered::link::tree::bot]:
    Source: 'aggregate/flat-verify/src/link/tree.rs' -/
def _root_.aggregate_flat_verify_registered.link.tree.bot
  (tr : transcript.whole.Reader) (c : link.tree.Level) :
  Result ((core.result.Result (link.tree.Bits × link.tree.Leaves) Refusal) ×
    transcript.whole.Reader)
  := do
  let i := alloc.vec.Vec.len c.position
  let w ← i - 4#usize
  let (map, tr1) ← transcript.whole.Reader.draw_map tr
  let e1 ← e.E.plus_one c.value
  let claim ← transcript.whole.Map.of map e1
  let i1 ← w + 8#usize
  let (r, tr2, claim1) ← rounds.plains tr1 i1 claim
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let e2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
        0#usize
    let e3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
        1#usize
    let e4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
        2#usize
    let e5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
        3#usize
    let i2 ← w + 5#usize
    let e6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val i2
    let i3 ← w + 6#usize
    let e7 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val i3
    let i4 ← w + 7#usize
    let e8 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val i4
    let e9 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
        4#usize
    let (r1, tr3) ← transcript.whole.Reader.read_whole 1#usize tr2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let table ← Array.index_usize val1 0#usize
      let (r2, tr4) ← transcript.whole.Reader.read_e tr3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let e10 ← e.E.Insts.CoreOpsArithMulEE.mul table val2
        let e11 ← transcript.whole.Map.of map e10
        let b ← e.E.Insts.CoreCmpPartialEqE.eq e11 claim1
        let r3 ← need b check.Check.Split
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let e12 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
              0#usize
          let e13 ← e.E.plus_one e12
          let e14 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
              1#usize
          let e15 ← e.E.plus_one e14
          let e16 ← e.E.Insts.CoreOpsArithMulEE.mul e13 e15
          let e17 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
              2#usize
          let e18 ← e.E.plus_one e17
          let e19 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice e.E) val
              3#usize
          let e20 ← e.E.plus_one e19
          let e21 ← e.E.Insts.CoreOpsArithMulEE.mul e18 e20
          let ones ← e.E.Insts.CoreOpsArithMulEE.mul e16 e21
          let s := alloc.vec.Vec.deref c.row
          let s1 ←
            lift (Array.to_slice (Array.make 4#usize [ e6, e7, e8, e9 ]))
          let i5 ← w + 5#usize
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              e.E) val { start := 5#usize, «end» := i5 }
          let p ← link.tree.in_order s s1 s2
          let i6 := alloc.vec.Vec.len c.row
          let e22 ← e.E.Insts.CoreOpsArithAddEE.add val2 ones
          let (r4, tr5) ←
            link.tree.on_bits tr4 i6 p e22
              (Array.make 4#usize [ e2, e3, e4, e5 ])
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let s3 ←
              lift (Array.to_slice (Array.make 4#usize [ e6, e7, e8, e9 ]))
            let i7 ← w + 5#usize
            let s4 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
                e.E) val { start := 5#usize, «end» := i7 }
            let second ← joined e.E.Insts.CoreMarkerCopy s3 s4
            ok (core.result.Result.Ok (val3,
              {
                weight := (Array.make 4#usize [ e2, e3, e4, e5 ]),
                first := c.position,
                second,
                value := table
              }), tr5)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (link.tree.Bits × link.tree.Leaves) (core.convert.FromSame
                Refusal) residual
            ok (r5, tr5)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (link.tree.Bits × link.tree.Leaves) (core.convert.FromSame
              Refusal) residual
          ok (r4, tr4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (link.tree.Bits × link.tree.Leaves) (core.convert.FromSame Refusal)
            residual
        ok (r3, tr4)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (link.tree.Bits × link.tree.Leaves) (core.convert.FromSame Refusal)
          residual
      ok (r2, tr3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (link.tree.Bits × link.tree.Leaves) (core.convert.FromSame Refusal)
        residual
    ok (r1, tr2)

end aggregate_flat_verify_registered
