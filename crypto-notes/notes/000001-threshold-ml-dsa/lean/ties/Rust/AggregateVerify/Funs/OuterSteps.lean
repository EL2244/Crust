-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OraclePlain
import Rust.AggregateVerify.Funs.OuterEmbed
import Rust.AggregateVerify.Funs.OuterKeccakLayers
import Rust.AggregateVerify.Funs.OuterLincheck
import Rust.AggregateVerify.Funs.OuterOpening
import Rust.AggregateVerify.Funs.OuterRounds
import Rust.AggregateVerify.Funs.Subfield
import Rust.AggregateVerify.Funs.TableOwn
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Field
import Rust.AggregateVerify.Types.Layout
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterEmbed
import Rust.AggregateVerify.Types.OuterOpening
import Rust.AggregateVerify.Types.OuterParams
import Rust.AggregateVerify.Types.OuterRounds
import Rust.AggregateVerify.Types.OuterSteps
import Rust.AggregateVerify.Types.Subfield
import Rust.AggregateVerify.Types.TableOwn
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::table::own::{aggregate_verify::table::own::Own}::value]:
    Source: 'aggregate/verify/src/table/own.rs' -/
def _root_.aggregate_verify.table.own.Own.value
  (self : table.own.Own) (p : Slice subfield.S2) (lam : outer.embed.Lam) :
  Result (core.result.Result subfield.S2 base.Error)
  := do
  let i := Slice.len p
  let i1 ← lift (UScalar.cast .Usize self.list.lty)
  let i2 ← lift (core.num.Usize.saturating_sub i i1)
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice subfield.S2) p
      { start := i2 }
  let i3 ← core.slice.Slice.iter s
  let (b, _) ←
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
      table.own.Own.value.closure.Insts.CoreOpsFunctionFnMutTupleSharedS2Bool
      i3 ()
  if b
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let o ← table.own.Own.planned self p lam
    match o with
    | none => table.own.Own.listed self p lam
    | some v => ok (core.result.Result.Ok v)

/-- [aggregate_verify::outer::steps::square_each]: loop body 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.steps.square_each_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : Slice subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice subfield.S2))
    (Slice subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 ← Slice.index_usize s i
    let s2 ← subfield.S2.Insts.Aggregate_verifySubfieldFe.sq s1
    let s3 ← Slice.update s i s2
    ok (cont (iter1, s3))

/-- [aggregate_verify::outer::steps::square_each]: loop 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.steps.square_each_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice subfield.S2) :
  Result (Slice subfield.S2)
  := do
  loop
    (fun (iter1, s1) => outer.steps.square_each_loop.body iter1 s1)
    (iter, s)

/-- [aggregate_verify::outer::steps::square_each]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.square_each
  (s : Slice subfield.S2) : Result (Slice subfield.S2) := do
  let i := Slice.len s
  outer.steps.square_each_loop { start := 0#usize, «end» := i } s

/-- [aggregate_verify::outer::steps::times_x]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.times_x (t : subfield.S2) : Result subfield.S2 := do
  let i ← Array.index_usize t 0#usize
  let i1 ← field.kmul_x i
  let i2 ← Array.index_usize t 1#usize
  let i3 ← field.kmul_x i2
  ok (Array.make 2#usize [ i1, i3 ])

/-- [aggregate_verify::outer::steps::packed]: loop body 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.steps.packed_loop.body
  (s : Slice subfield.S2) (t : subfield.S2) (z : Std.Usize) :
  Result (ControlFlow (subfield.S2 × Std.Usize) subfield.S2)
  := do
  if z > 0#usize
  then
    let z1 ← z - 1#usize
    let s1 ← outer.steps.times_x t
    let s2 ← Slice.index_usize s z1
    let t1 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s1 s2
    ok (cont (t1, z1))
  else ok (done t)

/-- [aggregate_verify::outer::steps::packed]: loop 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.steps.packed_loop
  (s : Slice subfield.S2) (t : subfield.S2) (z : Std.Usize) :
  Result subfield.S2
  := do
  loop
    (fun (t1, z1) => outer.steps.packed_loop.body s t1 z1)
    (t, z)

/-- [aggregate_verify::outer::steps::packed]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.packed (s : Slice subfield.S2) : Result subfield.S2 := do
  let z := Slice.len s
  outer.steps.packed_loop s subfield.S2.ZERO z

/-- [aggregate_verify::outer::steps::switch_claim]: loop body 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.steps.switch_claim_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec subfield.S2)
  (sums : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2) × (alloc.vec.Vec subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some _ =>
    let s1 := alloc.vec.Vec.deref s
    let s2 ← outer.steps.packed s1
    let sums1 ← alloc.vec.Vec.push sums s2
    let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s)
    let s4 ← outer.steps.square_each s3
    let s5 := deref_mut_back s4
    ok (cont (iter1, s5, sums1))

/-- [aggregate_verify::outer::steps::switch_claim]: loop 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.steps.switch_claim_loop
  (iter : core.ops.range.Range Std.Usize) (s : alloc.vec.Vec subfield.S2)
  (sums : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, s1, sums1) => outer.steps.switch_claim_loop.body iter1 s1
      sums1)
    (iter, s, sums)

/-- [aggregate_verify::outer::steps::switch_claim]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.switch_claim
  (coins : Slice subfield.S2) (s : alloc.vec.Vec subfield.S2) :
  Result subfield.S2
  := do
  let i := Slice.len coins
  let sums := alloc.vec.Vec.with_capacity subfield.S2 i
  let i1 := Slice.len coins
  let sums1 ←
    outer.steps.switch_claim_loop { start := 0#usize, «end» := i1 } s sums
  let s1 := alloc.vec.Vec.deref sums1
  outer.embed.dot coins s1

/-- [aggregate_verify::outer::steps::row_round]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.row_round
  (tr : outer.rounds.Rounds) (k : Std.Usize) (tau_k : subfield.S2)
  (claim : subfield.S2) :
  Result ((core.result.Result (subfield.S2 × subfield.S2) base.Error) ×
    outer.rounds.Rounds)
  := do
  if k >= 5#usize
  then
    let (r, tr1) ← outer.rounds.Rounds.read 2#usize tr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let u ← Array.index_usize val 0#usize
      let h ← Array.index_usize val 1#usize
      let (r1, tr2) ← outer.rounds.Rounds.pow tr1 3#u32
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, tr3) ← outer.rounds.Rounds.chal tr2
        let s ← subfield.S2.Insts.CoreOpsArithAddS2S2.add r2 subfield.S2.ONE
        let s1 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r2 s
        let s2 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s1 h
        let s3 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add claim s2
        let s4 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add r2 tau_k
        let s5 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s4 u
        let s6 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s3 s5
        ok (core.result.Result.Ok (s6, r2), tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (subfield.S2 × subfield.S2) (core.convert.FromSame base.Error)
            residual
        ok (r2, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (subfield.S2 × subfield.S2) (core.convert.FromSame base.Error)
          residual
      ok (r1, tr1)
  else
    let (r, tr1) ← outer.rounds.Rounds.read 3#usize tr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let c0 ← Array.index_usize val 0#usize
      let c2 ← Array.index_usize val 1#usize
      let c3 ← Array.index_usize val 2#usize
      let (r1, tr2) ← outer.rounds.Rounds.pow tr1 4#u32
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, tr3) ← outer.rounds.Rounds.chal tr2
        let s ← subfield.S2.Insts.CoreOpsArithAddS2S2.add claim c2
        let s1 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s c3
        let s2 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r2 c3
        let s3 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add c2 s2
        let s4 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r2 s3
        let s5 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s1 s4
        let s6 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r2 s5
        let s7 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add c0 s6
        ok (core.result.Result.Ok (s7, r2), tr3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (subfield.S2 × subfield.S2) (core.convert.FromSame base.Error)
            residual
        ok (r2, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (subfield.S2 × subfield.S2) (core.convert.FromSame base.Error)
          residual
      ok (r1, tr1)

/-- [aggregate_verify::outer::steps::row_rounds]: loop body 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.steps.row_rounds_loop.body
  (tau : Slice subfield.S2) (tr : outer.rounds.Rounds) (claim : subfield.S2)
  (rx : alloc.vec.Vec subfield.S2) (k : Std.Usize) :
  Result (ControlFlow (outer.rounds.Rounds × subfield.S2 × (alloc.vec.Vec
    subfield.S2) × Std.Usize) ((core.result.Result (subfield.S2 ×
    (alloc.vec.Vec subfield.S2)) base.Error) × outer.rounds.Rounds))
  := do
  if k > 0#usize
  then
    let k1 ← k - 1#usize
    let s ← Slice.index_usize tau k1
    let (r, tr1) ← outer.steps.row_round tr k1 s claim
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (claim1, s1) := val
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          subfield.S2) rx k1
      let rx1 := index_mut_back s1
      ok (cont (tr1, claim1, rx1, k1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (subfield.S2 × (alloc.vec.Vec subfield.S2)) (core.convert.FromSame
          base.Error) residual
      ok (done (r1, tr1))
  else ok (done (core.result.Result.Ok (claim, rx), tr))

/-- [aggregate_verify::outer::steps::row_rounds]: loop 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.steps.row_rounds_loop
  (tr : outer.rounds.Rounds) (tau : Slice subfield.S2) (claim : subfield.S2)
  (rx : alloc.vec.Vec subfield.S2) (k : Std.Usize) :
  Result ((core.result.Result (subfield.S2 × (alloc.vec.Vec subfield.S2))
    base.Error) × outer.rounds.Rounds)
  := do
  loop
    (fun (tr1, claim1, rx1, k1) => outer.steps.row_rounds_loop.body tau tr1
      claim1 rx1 k1)
    (tr, claim, rx, k)

/-- [aggregate_verify::outer::steps::row_rounds]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.row_rounds
  (tr : outer.rounds.Rounds) (tau : Slice subfield.S2) :
  Result ((core.result.Result (subfield.S2 × (alloc.vec.Vec subfield.S2))
    base.Error) × outer.rounds.Rounds)
  := do
  let rx ← alloc.slice.Slice.to_vec subfield.S2.Insts.CoreCloneClone tau
  let k := Slice.len tau
  outer.steps.row_rounds_loop tr tau subfield.S2.ZERO rx k

/-- [aggregate_verify::outer::steps::rows]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.rows
  (tr : outer.rounds.Rounds) (tau : Slice subfield.S2) (rho : subfield.S2) :
  Result ((core.result.Result ((alloc.vec.Vec subfield.S2) × (Array (field.E
    4#usize) 3#usize)) base.Error) × outer.rounds.Rounds)
  := do
  let (r, tr1) ← outer.steps.row_rounds tr tau
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (claim, rx) := val
    let (r1, tr2) ← outer.rounds.Rounds.read4 tr1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tr3) ← outer.rounds.Rounds.read4 tr2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, tr4) ← outer.rounds.Rounds.read4 tr3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s ← Slice.index_usize tau 4#usize
          let s1 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE s
          let s2 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              subfield.S2) rx 4#usize
          let s3 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE s2
          let s4 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s1 s3
          let s5 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice subfield.S2) tau
              { «end» := 4#usize }
          let s6 := alloc.vec.Vec.deref rx
          let s7 ← outer.embed.eq s5 s6
          let s8 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s4 s7
          let s9 ← Slice.index_usize tau 4#usize
          let s10 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
              subfield.S2) rx 4#usize
          let s11 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s9 s10
          let wl ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s8 s11
          let l ← outer.embed.Lam.new rho
          let e ←
            Array.index_usize (Array.make 3#usize [ val1, val2, val3 ]) 0#usize
          let e1 ←
            Array.index_usize (Array.make 3#usize [ val1, val2, val3 ]) 1#usize
          let e2 ← field.E.Insts.CoreOpsArithMulEE.mul e e1
          let e3 ←
            Array.index_usize (Array.make 3#usize [ val1, val2, val3 ]) 2#usize
          let e4 ← field.E.Insts.CoreOpsArithAddEE.add e2 e3
          let s12 ← outer.embed.Lam.of l e4
          let found ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul wl s12
          let b ← subfield.S2.Insts.CoreCmpPartialEqS2.eq found claim
          let r4 ← base.check b base.Check.Rows
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (rx,
              Array.make 3#usize [ val1, val2, val3 ]), tr4)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                ((alloc.vec.Vec subfield.S2) × (Array (field.E 4#usize)
                3#usize)) (core.convert.FromSame base.Error) residual
            ok (r5, tr4)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((alloc.vec.Vec subfield.S2) × (Array (field.E 4#usize) 3#usize))
              (core.convert.FromSame base.Error) residual
          ok (r4, tr4)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((alloc.vec.Vec subfield.S2) × (Array (field.E 4#usize) 3#usize))
            (core.convert.FromSame base.Error) residual
        ok (r3, tr3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((alloc.vec.Vec subfield.S2) × (Array (field.E 4#usize) 3#usize))
          (core.convert.FromSame base.Error) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((alloc.vec.Vec subfield.S2) × (Array (field.E 4#usize) 3#usize))
        (core.convert.FromSame base.Error) residual
    ok (r1, tr1)

/-- [aggregate_verify::outer::steps::batch]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.batch
  (tr : outer.rounds.Rounds) (kind : outer.params.Params)
  (slices : alloc.vec.Vec subfield.S2) (stmt : Slice Std.U64) :
  Result ((core.result.Result outer.steps.Batch base.Error) ×
    outer.rounds.Rounds)
  := do
  let i ← base.Layout.m kind.lay
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← i1 + 7#u32
  let (r, tr1) ← outer.rounds.Rounds.pow tr i2
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (v, tr2) ← outer.rounds.Rounds.chals tr1 6#usize
    let s := alloc.vec.Vec.deref v
    let delta ← outer.embed.eq_table s
    let i3 ← base.Layout.m kind.lay
    let (tau, tr3) ← outer.rounds.Rounds.chals tr2 i3
    let (rho, tr4) ← outer.rounds.Rounds.chal tr3
    let s1 := alloc.vec.Vec.deref tau
    let (r1, tr5) ← outer.steps.rows tr4 s1 rho
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (rx, v1) := val
      let (r2, tr6) ← outer.rounds.Rounds.nonce tr5 kind.gm
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (rs, tr7) ← outer.rounds.Rounds.chals tr6 2#usize
        let (rh, tr8) ← outer.rounds.Rounds.chal tr7
        let (ts, tr9) ← outer.rounds.Rounds.chals tr8 kind.lay.sl
        let lam ← outer.embed.Lam.new rh
        let (m, tr10) ← outer.rounds.Rounds.chals tr9 2#usize
        let s2 := alloc.vec.Vec.deref rs
        let v2 ← outer.embed.eq_table s2
        let s3 := alloc.vec.Vec.deref v2
        let e ← Array.index_usize v1 0#usize
        let s4 ← outer.embed.Lam.of lam e
        let e1 ← Array.index_usize v1 1#usize
        let s5 ← outer.embed.Lam.of lam e1
        let e2 ← Array.index_usize v1 2#usize
        let s6 ← outer.embed.Lam.of lam e2
        let s7 ← lift (Array.to_slice (Array.make 3#usize [ s4, s5, s6 ]))
        let rows ← outer.embed.dot s3 s7
        let s8 := alloc.vec.Vec.deref delta
        let s9 ← outer.steps.switch_claim s8 slices
        let s10 := alloc.vec.Vec.deref m
        let s11 := alloc.vec.Vec.deref ts
        let v3 ← outer.embed.eq_table s11
        let s12 := alloc.vec.Vec.deref v3
        let s13 ← outer.embed.dot_k s12 stmt
        let s14 ← lift (Array.to_slice (Array.make 2#usize [ rows, s13 ]))
        let s15 ← outer.embed.dot s10 s14
        let claim ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s9 s15
        ok (core.result.Result.Ok { delta, rx, rs, lam, ts, m, claim }, tr10)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            outer.steps.Batch (core.convert.FromSame base.Error) residual
        ok (r3, tr6)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          outer.steps.Batch (core.convert.FromSame base.Error) residual
      ok (r2, tr5)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.steps.Batch (core.convert.FromSame base.Error) residual
    ok (r1, tr1)

/-- [aggregate_verify::outer::steps::switch_weight]: loop body 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.steps.switch_weight_loop.body
  (p : Slice subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (rp : alloc.vec.Vec subfield.S2) (each : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2) × (alloc.vec.Vec subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done each)
  | some _ =>
    let s := alloc.vec.Vec.deref rp
    let s1 ← outer.embed.eq s p
    let each1 ← alloc.vec.Vec.push each s1
    let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut rp)
    let s3 ← outer.steps.square_each s2
    let rp1 := deref_mut_back s3
    ok (cont (iter1, rp1, each1))

/-- [aggregate_verify::outer::steps::switch_weight]: loop 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.steps.switch_weight_loop
  (iter : core.ops.range.Range Std.Usize) (rp : alloc.vec.Vec subfield.S2)
  (p : Slice subfield.S2) (each : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, rp1, each1) => outer.steps.switch_weight_loop.body p iter1 rp1
      each1)
    (iter, rp, each)

/-- [aggregate_verify::outer::steps::switch_weight]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.switch_weight
  (coins : Slice subfield.S2) (rp : alloc.vec.Vec subfield.S2)
  (p : Slice subfield.S2) :
  Result subfield.S2
  := do
  let i := Slice.len coins
  let each := alloc.vec.Vec.with_capacity subfield.S2 i
  let i1 := Slice.len coins
  let each1 ←
    outer.steps.switch_weight_loop { start := 0#usize, «end» := i1 } rp p each
  let s := alloc.vec.Vec.deref each1
  outer.embed.dot coins s

/-- [aggregate_verify::outer::steps::close]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.close
  (opened : outer.opening.Opened) (b : outer.steps.Batch)
  (rho : alloc.vec.Vec subfield.S2) (weights : Array subfield.S2 2#usize) :
  Result (core.result.Result Unit base.Error)
  := do
  let s := alloc.vec.Vec.deref b.delta
  let s1 := alloc.vec.Vec.deref opened.point
  let s2 ← outer.steps.switch_weight s rho s1
  let s3 := alloc.vec.Vec.deref b.m
  let s4 ← lift (Array.to_slice weights)
  let s5 ← outer.embed.dot s3 s4
  let s6 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s2 s5
  outer.opening.Opened.close opened s6

/-- [aggregate_verify::outer::steps::stacked]: loop body 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.steps.stacked_loop.body
  (ty : Std.U32) (iter : core.ops.range.Range Std.Usize)
  (point : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done point)
  | some i =>
    let i1 ← ty >>> i
    let i2 ← lift (i1 &&& 1#u32)
    let i3 ← lift (core.convert.num.FromU64U32.from i2)
    let point1 ←
      alloc.vec.Vec.push point (Array.make 2#usize [ i3, 0#u64 ] : Array
        Std.U64 2#usize)
    ok (cont (iter1, point1))

/-- [aggregate_verify::outer::steps::stacked]: loop 0:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.steps.stacked_loop
  (iter : core.ops.range.Range Std.Usize) (ty : Std.U32)
  (point : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, point1) => outer.steps.stacked_loop.body ty iter1 point1)
    (iter, point)

/-- [aggregate_verify::outer::steps::stacked]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.stacked
  (lay : base.Layout) (stack : layout.Stack) (ty : Std.U32)
  (b : outer.steps.Batch) (p : Slice subfield.S2) :
  Result (core.result.Result ((alloc.vec.Vec subfield.S2) × subfield.S2)
    base.Error)
  := do
  let (u, rest) ← core.slice.Slice.split_at p lay.lu
  let i ← stack.mu_max + stack.m_max
  let i1 ← i + 2#usize
  let i2 ← i1 + stack.lty
  let point := alloc.vec.Vec.with_capacity subfield.S2 i2
  let s ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      subfield.S2) rest { «end» := 6#usize }
  let point1 ←
    alloc.vec.Vec.extend_from_slice subfield.S2.Insts.CoreCloneClone point s
  let point2 ←
    alloc.vec.Vec.extend_from_slice subfield.S2.Insts.CoreCloneClone point1 u
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice subfield.S2) rest
      { start := 6#usize }
  let point3 ←
    alloc.vec.Vec.extend_from_slice subfield.S2.Insts.CoreCloneClone point2 s1
  let i3 ← base.Layout.top lay
  let i4 ← 1#u64 <<< lay.sl
  let o ← lift (U64.checked_sub i3 i4)
  let r ← core.option.Option.ok_or o base.Error.Encoding
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i5 ← val >>> lay.sl
    let block ← lift (UScalar.cast .Usize i5)
    let s2 := alloc.vec.Vec.deref b.ts
    let s3 := alloc.vec.Vec.deref point3
    let s4 ← outer.embed.eq s2 s3
    let s5 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice
        subfield.S2) point3 { start := lay.sl }
    let s6 ←
      outer.keccak_layers.eq_bits subfield.S2.Insts.Aggregate_verifySubfieldFe
        s5 block
    let statement1 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s4 s6
    let point4 ←
      alloc.vec.Vec.resize subfield.S2.Insts.CoreCloneClone point3 stack.mu_max
        subfield.S2.ZERO
    let s7 := alloc.vec.Vec.deref b.rx
    let point5 ←
      alloc.vec.Vec.extend_from_slice subfield.S2.Insts.CoreCloneClone point4
        s7
    let i6 ← stack.mu_max + stack.m_max
    let point6 ←
      alloc.vec.Vec.resize subfield.S2.Insts.CoreCloneClone point5 i6
        subfield.S2.ZERO
    let s8 := alloc.vec.Vec.deref b.rs
    let point7 ←
      alloc.vec.Vec.extend_from_slice subfield.S2.Insts.CoreCloneClone point6
        s8
    let point8 ←
      outer.steps.stacked_loop { start := 0#usize, «end» := stack.lty } ty
        point7
    ok (core.result.Result.Ok (point8, statement1))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((alloc.vec.Vec subfield.S2) × subfield.S2) (core.convert.FromSame
      base.Error) residual

/-- [aggregate_verify::outer::steps::key_of]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.key_of
  («class» : Std.U8) (known : Slice Std.U64) :
  Result (Array Std.U64 8#usize)
  := do
  oracle.plain.statement_key «class» known

/-- [aggregate_verify::outer::steps::known_words]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.known_words
  (id : Array Std.U64 8#usize) (type_word : Std.U64) (stmt : Slice Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len stmt
  let i1 ← 8#usize + i
  let known := alloc.vec.Vec.with_capacity Std.U64 i1
  let s ← lift (Array.to_slice id)
  let known1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 known s
  let known2 ← alloc.vec.Vec.push known1 type_word
  let s1 ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) stmt
      { start := 1#usize }
  alloc.vec.Vec.extend_from_slice core.clone.CloneU64 known2 s1

/-- [aggregate_verify::outer::steps::guards]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.guards
  (lay : base.Layout) (stack : layout.Stack) (c : outer.steps.Claimed) :
  Result (core.result.Result Unit base.Error)
  := do
  let i := Slice.len c.stmt
  if i < 2#usize
  then ok (core.result.Result.Err base.Error.Encoding)
  else
    let i1 := Slice.len c.stmt
    let i2 ← 1#usize <<< lay.sl
    if i1 > i2
    then ok (core.result.Result.Err base.Error.Encoding)
    else
      if stack.lty > 32#usize
      then ok (core.result.Result.Err base.Error.Encoding)
      else
        if stack.lty < 32#usize
        then
          let i3 ← c.ty >>> stack.lty
          let r ← base.check (i3 = 0#u32) base.Check.TypeCode
          let b ← core.result.Result.is_err r
          if b
          then ok (core.result.Result.Err base.Error.Encoding)
          else
            let i4 ← Slice.index_usize c.stmt 1#usize
            let i5 ← lift (i4 &&& 1#u64)
            let i6 ← Slice.index_usize c.stmt 1#usize
            let i7 ← 1#u64 <<< 16#i32
            base.check ((i5 = 1#u64) && (i6 < i7)) base.Check.Level
        else
          let i3 ← Slice.index_usize c.stmt 1#usize
          let i4 ← lift (i3 &&& 1#u64)
          let i5 ← Slice.index_usize c.stmt 1#usize
          let i6 ← 1#u64 <<< 16#i32
          base.check ((i4 = 1#u64) && (i5 < i6)) base.Check.Level

/-- [aggregate_verify::outer::steps::start]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.start
  (kind : outer.params.Params) (stack : layout.Stack) (c : outer.steps.Claimed)
  (proof : Slice Std.U64) :
  Result (core.result.Result (outer.rounds.Rounds × (Array Std.U64 4#usize) ×
    (outer.opening.Points × (Array (Array subfield.S2 2#usize) 5#usize)))
    base.Error)
  := do
  let r ← outer.steps.guards kind.lay stack c
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← lift (core.convert.num.FromU64U32.from c.ty)
    let i1 ← kind.ix <<< 32#i32
    let i2 ← i + i1
    let known ← outer.steps.known_words c.id i2 c.stmt
    let s := alloc.vec.Vec.deref known
    let a ← outer.steps.key_of c.class s
    let r1 ← outer.rounds.Rounds.keyed a c.class kind.nonce_bits proof
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue r2 =>
      let s1 := alloc.vec.Vec.deref known
      let tr ← outer.rounds.Rounds.absorb r2 s1
      let (r3, tr1) ← outer.rounds.Rounds.words tr 1#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r4, tr2) ← outer.rounds.Rounds.digest tr1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let (r5, tr3) ← outer.opening.Points.draw tr2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (r6, tr4) ← outer.opening.halves tr3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (tr4, val, (val1, val2)))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (outer.rounds.Rounds × (Array Std.U64 4#usize) ×
                (outer.opening.Points × (Array (Array subfield.S2 2#usize)
                5#usize))) (core.convert.FromSame base.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (outer.rounds.Rounds × (Array Std.U64 4#usize) ×
              (outer.opening.Points × (Array (Array subfield.S2 2#usize)
              5#usize))) (core.convert.FromSame base.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (outer.rounds.Rounds × (Array Std.U64 4#usize) ×
            (outer.opening.Points × (Array (Array subfield.S2 2#usize)
            5#usize))) (core.convert.FromSame base.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (outer.rounds.Rounds × (Array Std.U64 4#usize) ×
          (outer.opening.Points × (Array (Array subfield.S2 2#usize) 5#usize)))
          (core.convert.FromSame base.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (outer.rounds.Rounds × (Array Std.U64 4#usize) × (outer.opening.Points
        × (Array (Array subfield.S2 2#usize) 5#usize))) (core.convert.FromSame
        base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (outer.rounds.Rounds × (Array Std.U64 4#usize) × (outer.opening.Points ×
      (Array (Array subfield.S2 2#usize) 5#usize))) (core.convert.FromSame
      base.Error) residual

/-- [aggregate_verify::outer::steps::check_outer]:
    Source: 'aggregate/verify/src/outer/steps.rs' -/
def _root_.aggregate_verify.outer.steps.check_outer
  (kind : outer.params.Params) (stack : layout.Stack) (c : outer.steps.Claimed)
  (proof : Slice Std.U64) (own : table.own.Own) :
  Result (core.result.Result Unit base.Error)
  := do
  let r ← outer.steps.start kind stack c proof
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue t =>
    let (r1, root, first) := t
    let (r2, tr) ←
      outer.lincheck.front subfield.S2.Insts.Aggregate_verifySubfieldFe
        outer.rounds.Rounds.Insts.Aggregate_verifyOuterKeccak_layersFrontTxS2
        r1 kind.lay
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r3, tr1) ← outer.steps.batch tr kind val.slices c.stmt
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref kind.levels
        let (r4, tr2) ← outer.opening.rounds tr1 s root val1.claim first
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s1 := alloc.vec.Vec.deref val2.point
          let r5 ← outer.steps.stacked kind.lay stack c.ty val1 s1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let (point, statement1) := val3
            let s2 := alloc.vec.Vec.deref point
            let r6 ← table.own.Own.value own s2 val1.lam
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let r7 ←
                outer.steps.close val2 val1 val.rho
                  (Array.make 2#usize [ val4, statement1 ])
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r7
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                outer.rounds.Rounds.finish tr2
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame base.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame base.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit (core.convert.FromSame base.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame base.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame base.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame base.Error) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame base.Error) residual

end aggregate_verify
