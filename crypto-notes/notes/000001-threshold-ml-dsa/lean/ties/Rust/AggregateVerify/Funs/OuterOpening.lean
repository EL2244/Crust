-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Field
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OuterEmbed
import Rust.AggregateVerify.Funs.OuterParams
import Rust.AggregateVerify.Funs.OuterPoints
import Rust.AggregateVerify.Funs.OuterRounds
import Rust.AggregateVerify.Funs.Subfield
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OraclePlain
import Rust.AggregateVerify.Types.OuterOpening
import Rust.AggregateVerify.Types.OuterParams
import Rust.AggregateVerify.Types.OuterRounds
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::outer::opening::query_weight]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.query_weight_loop.body
  (x : Slice Std.U64) (p : Slice subfield.S2)
  (iter : core.ops.range.Range Std.Usize) (w : subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2)
    subfield.S2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some b =>
    let s ← Slice.index_usize p b
    let s1 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE s
    let s2 ← Slice.index_usize p b
    let i ← Slice.index_usize x b
    let s3 ← subfield.S2.Insts.Aggregate_verifySubfieldFe.mul_k s2 i
    let s4 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s1 s3
    let w1 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul w s4
    ok (cont (iter1, w1))

/-- [aggregate_verify::outer::opening::query_weight]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.query_weight_loop
  (iter : core.ops.range.Range Std.Usize) (x : Slice Std.U64)
  (p : Slice subfield.S2) (w : subfield.S2) :
  Result subfield.S2
  := do
  loop
    (fun (iter1, w1) => outer.opening.query_weight_loop.body x p iter1 w1)
    (iter, w)

/-- [aggregate_verify::outer::opening::query_weight]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.query_weight
  (g : subfield.S2) (x : Slice Std.U64) (p : Slice subfield.S2) :
  Result subfield.S2
  := do
  let i := Slice.len p
  outer.opening.query_weight_loop { start := 0#usize, «end» := i } x p g

/-- [aggregate_verify::outer::opening::sample_weight]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.sample_weight_loop.body
  (s : Slice subfield.S2) (p : Slice subfield.S2)
  (iter : core.ops.range.Range Std.Usize) (w : subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2)
    subfield.S2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done w)
  | some b =>
    let s1 ← Slice.index_usize p b
    let s2 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE s1
    let s3 ← Slice.index_usize p b
    let s4 ← Slice.index_usize s b
    let s5 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s3 s4
    let s6 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s2 s5
    let w1 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul w s6
    ok (cont (iter1, w1))

/-- [aggregate_verify::outer::opening::sample_weight]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.sample_weight_loop
  (iter : core.ops.range.Range Std.Usize) (s : Slice subfield.S2)
  (p : Slice subfield.S2) (w : subfield.S2) :
  Result subfield.S2
  := do
  loop
    (fun (iter1, w1) => outer.opening.sample_weight_loop.body s p iter1 w1)
    (iter, w)

/-- [aggregate_verify::outer::opening::sample_weight]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.sample_weight
  (g : subfield.S2) (s : Slice subfield.S2) (p : Slice subfield.S2) :
  Result subfield.S2
  := do
  let i := Slice.len p
  outer.opening.sample_weight_loop { start := 0#usize, «end» := i } s p g

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Batched}::weight]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.Batched.weight_loop0.body
  (v : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2)))
  (p : Slice subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (sum : subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2)
    subfield.S2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (s, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (subfield.S2 ×
        (alloc.vec.Vec subfield.S2))) v i
    let (_, v1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (subfield.S2 ×
        (alloc.vec.Vec subfield.S2))) v i
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← outer.opening.sample_weight s s1 p
    let sum1 ← subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign sum s2
    ok (cont (iter1, sum1))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Batched}::weight]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.Batched.weight_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2)))
  (p : Slice subfield.S2) (sum : subfield.S2) :
  Result subfield.S2
  := do
  loop
    (fun (iter1, sum1) => outer.opening.Batched.weight_loop0.body v p iter1
      sum1)
    (iter, sum)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Batched}::weight]: loop body 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.Batched.weight_loop1.body
  (v : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec Std.U64)))
  (p : Slice subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (sum : subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2)
    subfield.S2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let (s, _) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (subfield.S2 ×
        (alloc.vec.Vec Std.U64))) v i
    let (_, v1) ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (subfield.S2 ×
        (alloc.vec.Vec Std.U64))) v i
    let s1 := alloc.vec.Vec.deref v1
    let s2 ← outer.opening.query_weight s s1 p
    let sum1 ← subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign sum s2
    ok (cont (iter1, sum1))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Batched}::weight]: loop 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.Batched.weight_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec Std.U64)))
  (p : Slice subfield.S2) (sum : subfield.S2) :
  Result subfield.S2
  := do
  loop
    (fun (iter1, sum1) => outer.opening.Batched.weight_loop1.body v p iter1
      sum1)
    (iter, sum)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Batched}::weight]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.Batched.weight
  (self : outer.opening.Batched) (p : Slice subfield.S2) :
  Result subfield.S2
  := do
  let p1 ←
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice
      subfield.S2) p { «end» := self.n }
  let i := alloc.vec.Vec.len self.samples
  let sum ←
    outer.opening.Batched.weight_loop0 { start := 0#usize, «end» := i }
      self.samples p1 subfield.S2.ZERO
  let i1 := alloc.vec.Vec.len self.queries
  outer.opening.Batched.weight_loop1 { start := 0#usize, «end» := i1 }
    self.queries p1 sum

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Opened}::close]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.Opened.close_loop.body
  (v : alloc.vec.Vec subfield.S2) (v1 : alloc.vec.Vec outer.opening.Batched)
  (iter : core.ops.range.Range Std.Usize) (weight : subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2)
    subfield.S2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done weight)
  | some i =>
    let b ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        outer.opening.Batched) v1 i
    let s := alloc.vec.Vec.deref v
    let s1 ← outer.opening.Batched.weight b s
    let weight1 ←
      subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign weight s1
    ok (cont (iter1, weight1))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Opened}::close]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.Opened.close_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec subfield.S2)
  (v1 : alloc.vec.Vec outer.opening.Batched) (weight : subfield.S2) :
  Result subfield.S2
  := do
  loop
    (fun (iter1, weight1) => outer.opening.Opened.close_loop.body v v1 iter1
      weight1)
    (iter, weight)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Opened}::close]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.Opened.close
  (self : outer.opening.Opened) (om0 : subfield.S2) :
  Result (core.result.Result Unit base.Error)
  := do
  let i := alloc.vec.Vec.len self.batched
  let weight ←
    outer.opening.Opened.close_loop { start := 0#usize, «end» := i } 
      self.point self.batched om0
  let s ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
      subfield.S2) self.point { «end» := self.n }
  let v ← outer.embed.eq_table s
  let s1 := alloc.vec.Vec.deref v
  let s2 := alloc.vec.Vec.deref self.table
  let s3 ← outer.embed.dot s1 s2
  let found ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul weight s3
  let b ← subfield.S2.Insts.CoreCmpPartialEqS2.eq found self.claim
  base.check b base.Check.OpeningFinal

/-- [aggregate_verify::outer::opening::pairs]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.pairs_loop.body
  (b : Slice subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array subfield.S2 2#usize) 5#usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array (Array
    subfield.S2 2#usize) 5#usize)) (Array (Array subfield.S2 2#usize) 5#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done p)
  | some s =>
    let i ← 2#usize * s
    let s1 ← Slice.index_usize b i
    let i1 ← 2#usize * s
    let i2 ← i1 + 1#usize
    let s2 ← Slice.index_usize b i2
    let a ←
      Array.update p s (Array.make 2#usize [ s1, s2 ] : Array subfield.S2
        2#usize)
    ok (cont (iter1, a))

/-- [aggregate_verify::outer::opening::pairs]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.pairs_loop
  (iter : core.ops.range.Range Std.Usize) (b : Slice subfield.S2)
  (p : Array (Array subfield.S2 2#usize) 5#usize) :
  Result (Array (Array subfield.S2 2#usize) 5#usize)
  := do
  loop
    (fun (iter1, p1) => outer.opening.pairs_loop.body b iter1 p1)
    (iter, p)

/-- [aggregate_verify::outer::opening::pairs]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.pairs
  (b : Slice subfield.S2) :
  Result (Array (Array subfield.S2 2#usize) 5#usize)
  := do
  let a := Array.repeat 2#usize subfield.S2.ZERO
  let p := Array.repeat 5#usize a
  outer.opening.pairs_loop { start := 0#usize, «end» := outer.params.SAMPLES }
    b p

/-- [aggregate_verify::outer::opening::halves]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.halves
  (tr : outer.rounds.Rounds) :
  Result ((core.result.Result (Array (Array subfield.S2 2#usize) 5#usize)
    base.Error) × outer.rounds.Rounds)
  := do
  let i ← 2#usize * outer.params.SAMPLES
  let (r, tr1) ← outer.rounds.Rounds.read_n tr i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s := alloc.vec.Vec.deref val
    let a ← outer.opening.pairs s
    ok (core.result.Result.Ok a, tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array (Array subfield.S2 2#usize) 5#usize) (core.convert.FromSame
        base.Error) residual
    ok (r1, tr1)

/-- [aggregate_verify::outer::opening::differ]: loop body 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.differ_loop0_loop0.body
  (p : Array (Array subfield.S2 2#usize) 5#usize) (s : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j =>
    let a ← Array.index_usize p j
    let s1 ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize p s
    let s2 ← Array.index_usize a1 0#usize
    let b ←
      core.cmp.PartialEq.ne.trait_default subfield.S2.Insts.CoreCmpPartialEqS2
        s1 s2
    ok (cont (iter1, all && b))

/-- [aggregate_verify::outer::opening::differ]: loop 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.differ_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array subfield.S2 2#usize) 5#usize) (all : Bool) (s : Std.Usize)
  :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => outer.opening.differ_loop0_loop0.body p s iter1 all1)
    (iter, all)

/-- [aggregate_verify::outer::opening::differ]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.differ_loop0.body
  (p : Array (Array subfield.S2 2#usize) 5#usize)
  (iter : core.ops.range.Range Std.Usize) (all : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some s =>
    let all1 ←
      outer.opening.differ_loop0_loop0 { start := 0#usize, «end» := s } p all s
    ok (cont (iter1, all1))

/-- [aggregate_verify::outer::opening::differ]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.differ_loop0
  (iter : core.ops.range.Range Std.Usize)
  (p : Array (Array subfield.S2 2#usize) 5#usize) (all : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, all1) => outer.opening.differ_loop0.body p iter1 all1)
    (iter, all)

/-- [aggregate_verify::outer::opening::differ]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.opening.differ
  (p : Array (Array subfield.S2 2#usize) 5#usize) : Result Bool := do
  outer.opening.differ_loop0
    { start := 1#usize, «end» := outer.params.SAMPLES } p true

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Points}::draw]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.Points.draw
  (tr : outer.rounds.Rounds) :
  Result ((core.result.Result outer.opening.Points base.Error) ×
    outer.rounds.Rounds)
  := do
  let i ← 2#usize * outer.params.SAMPLES
  let (v, tr1) ← outer.rounds.Rounds.chals tr i
  let s := alloc.vec.Vec.deref v
  let p ← outer.opening.pairs s
  let b ← outer.opening.differ p
  let r ← base.check b base.Check.EqualPoints
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok p, tr1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.opening.Points (core.convert.FromSame base.Error) residual
    ok (r1, tr1)

/-- [aggregate_verify::outer::opening::final_rounds]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.final_rounds_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : outer.rounds.Rounds)
  (st : outer.opening.State) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × outer.rounds.Rounds ×
    outer.opening.State) ((core.result.Result Unit base.Error) ×
    outer.rounds.Rounds × outer.opening.State))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok (), tr, st))
  | some _ =>
    let (r, tr1) ← outer.rounds.Rounds.read 2#usize tr
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let c0 ← Array.index_usize val 0#usize
      let c2 ← Array.index_usize val 1#usize
      let (r1, tr2) ← outer.rounds.Rounds.pow tr1 2#u32
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, tr3) ← outer.rounds.Rounds.chal tr2
        let s ← subfield.S2.Insts.CoreOpsArithAddS2S2.add st.claim c2
        let s1 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r2 c2
        let s2 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s s1
        let s3 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r2 s2
        let s4 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add c0 s3
        let v ← alloc.vec.Vec.push st.drawn r2
        ok (cont (iter1, tr3, { st with claim := s4, drawn := v }))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame base.Error) residual
        ok (done (r2, tr2, st))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame base.Error) residual
      ok (done (r1, tr1, st))

/-- [aggregate_verify::outer::opening::final_rounds]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.final_rounds_loop
  (iter : core.ops.range.Range Std.Usize) (tr : outer.rounds.Rounds)
  (st : outer.opening.State) :
  Result ((core.result.Result Unit base.Error) × outer.rounds.Rounds ×
    outer.opening.State)
  := do
  loop
    (fun (iter1, tr1, st1) => outer.opening.final_rounds_loop.body iter1 tr1
      st1)
    (iter, tr, st)

/-- [aggregate_verify::outer::opening::final_rounds]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.opening.final_rounds
  (tr : outer.rounds.Rounds) (n : Std.Usize) (st : outer.opening.State) :
  Result ((core.result.Result Unit base.Error) × outer.rounds.Rounds ×
    outer.opening.State)
  := do
  outer.opening.final_rounds_loop { start := 0#usize, «end» := n } tr st

/-- [aggregate_verify::outer::opening::push_elements]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.push_elements_loop.body
  (row : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← 2#usize * j
    let i1 ← Slice.index_usize row i
    let i2 ← 2#usize * j
    let i3 ← i2 + 1#usize
    let i4 ← Slice.index_usize row i3
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ i1, i4 ] : Array Std.U64
        2#usize)
    ok (cont (iter1, out1))

/-- [aggregate_verify::outer::opening::push_elements]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.push_elements_loop
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec subfield.S2)
  (row : Slice Std.U64) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, out1) => outer.opening.push_elements_loop.body row iter1 out1)
    (iter, out)

/-- [aggregate_verify::outer::opening::push_elements]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.push_elements
  (out : alloc.vec.Vec subfield.S2) (row : Slice Std.U64) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  let i := Slice.len row
  let i1 ← i / 2#usize
  outer.opening.push_elements_loop { start := 0#usize, «end» := i1 } out row

/-- [aggregate_verify::outer::opening::tensor]: loop body 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.tensor_loop0_loop0.body
  (p : Slice Std.U64) (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) t i
    let i2 ← Slice.index_usize p b
    let i3 ← field.kmul i1 i2
    let t1 ← alloc.vec.Vec.push t i3
    ok (cont (iter1, t1))

/-- [aggregate_verify::outer::opening::tensor]: loop 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.tensor_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U64)
  (t : alloc.vec.Vec Std.U64) (b : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, t1) => outer.opening.tensor_loop0_loop0.body p b iter1 t1)
    (iter, t)

/-- [aggregate_verify::outer::opening::tensor]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.tensor_loop0.body
  (p : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (t : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done t)
  | some b =>
    let i := alloc.vec.Vec.len t
    let t1 ←
      outer.opening.tensor_loop0_loop0 { start := 0#usize, «end» := i } p t b
    ok (cont (iter1, t1))

/-- [aggregate_verify::outer::opening::tensor]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.tensor_loop0
  (iter : core.ops.range.Range Std.Usize) (p : Slice Std.U64)
  (t : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, t1) => outer.opening.tensor_loop0.body p iter1 t1)
    (iter, t)

/-- [aggregate_verify::outer::opening::tensor]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.tensor
  (p : Slice Std.U64) (bits : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  let i ← 1#usize <<< bits
  let t := alloc.vec.Vec.with_capacity Std.U64 i
  let t1 ← alloc.vec.Vec.push t 1#u64
  let i1 := Slice.len p
  let i2 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize bits i1
  outer.opening.tensor_loop0 { start := 0#usize, «end» := i2 } p t1

/-- [aggregate_verify::outer::opening::index_bits]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.index_bits_loop.body
  (len : Std.Usize) (bits : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i ← 1#usize <<< bits
  if i < len
  then let bits1 ← bits + 1#usize
       ok (cont bits1)
  else ok (done bits)

/-- [aggregate_verify::outer::opening::index_bits]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.index_bits_loop
  (len : Std.Usize) (bits : Std.Usize) : Result Std.Usize := do
  loop
    (fun bits1 => outer.opening.index_bits_loop.body len bits1)
    bits

/-- [aggregate_verify::outer::opening::index_bits]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.opening.index_bits (len : Std.Usize) : Result Std.Usize := do
  outer.opening.index_bits_loop len 0#usize

/-- [aggregate_verify::outer::opening::encoded]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.encoded_loop.body
  (a : Slice subfield.S2) (low : Std.Usize) (near : alloc.vec.Vec Std.U64)
  (far : alloc.vec.Vec Std.U64) (iter : core.ops.range.Range Std.Usize)
  (s : subfield.Wide2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.Wide2)
    subfield.Wide2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some q =>
    let «from» ← q <<< low
    let i := Slice.len a
    let i1 ← 1#usize <<< low
    let i2 ← «from» + i1
    let i3 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i i2
    let block ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        subfield.S2) a { start := «from», «end» := i3 }
    let s1 := alloc.vec.Vec.deref near
    let s2 ← outer.embed.dot_k block s1
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) far q
    let s3 ← subfield.Wide2.add_mul_k s s2 i4
    ok (cont (iter1, s3))

/-- [aggregate_verify::outer::opening::encoded]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.encoded_loop
  (iter : core.ops.range.Range Std.Usize) (a : Slice subfield.S2)
  (low : Std.Usize) (near : alloc.vec.Vec Std.U64)
  (far : alloc.vec.Vec Std.U64) (s : subfield.Wide2) :
  Result subfield.Wide2
  := do
  loop
    (fun (iter1, s1) => outer.opening.encoded_loop.body a low near far iter1
      s1)
    (iter, s)

/-- [aggregate_verify::outer::opening::encoded]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.encoded
  (a : Slice subfield.S2) (factors : Slice Std.U64) : Result subfield.S2 := do
  let i := Slice.len a
  let i1 ← outer.opening.index_bits i
  let low ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize i1 4#usize
  let i2 := Slice.len a
  let i3 ← 1#usize <<< low
  let blocks ← core.num.Usize.div_ceil i2 i3
  let near ← outer.opening.tensor factors low
  let s ←
    core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U64) factors
      { start := low }
  let i4 ← outer.opening.index_bits blocks
  let far ← outer.opening.tensor s i4
  let s1 ← subfield.Wide2.zero
  let i5 := alloc.vec.Vec.len far
  let i6 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize blocks i5
  let s2 ←
    outer.opening.encoded_loop { start := 0#usize, «end» := i6 } a low near far
      s1
  subfield.Wide2.reduce s2

/-- [aggregate_verify::outer::opening::over]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.over
  (o : Slice subfield.S2) (factors : Slice Std.U64) : Result subfield.S2 := do
  let s ← outer.opening.encoded o factors
  let i := Slice.len factors
  let i1 ← i - 1#usize
  let i2 ← Slice.index_usize factors i1
  subfield.S2.Insts.Aggregate_verifySubfieldFe.mul_k s i2

/-- [aggregate_verify::outer::opening::halve]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.halve_loop.body
  (half : Std.Usize) (keep : subfield.S2) (take : subfield.S2)
  (iter : core.ops.range.Range Std.Usize) (row : Slice subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice subfield.S2))
    (Slice subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some j =>
    let s ← subfield.Wide2.zero
    let s1 ← Slice.index_usize row j
    let s2 ← subfield.Wide2.add_mul s keep s1
    let i ← j + half
    let s3 ← Slice.index_usize row i
    let s4 ← subfield.Wide2.add_mul s2 take s3
    let s5 ← subfield.Wide2.reduce s4
    let s6 ← Slice.update row j s5
    ok (cont (iter1, s6))

/-- [aggregate_verify::outer::opening::halve]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.halve_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice subfield.S2)
  (half : Std.Usize) (keep : subfield.S2) (take : subfield.S2) :
  Result (Slice subfield.S2)
  := do
  loop
    (fun (iter1, row1) => outer.opening.halve_loop.body half keep take iter1
      row1)
    (iter, row)

/-- [aggregate_verify::outer::opening::halve]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.opening.halve
  (row : Slice subfield.S2) (half : Std.Usize) (keep : subfield.S2)
  (take : subfield.S2) :
  Result (Slice subfield.S2)
  := do
  outer.opening.halve_loop { start := 0#usize, «end» := half } row half keep
    take

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Fold}::of]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.Fold.of_loop.body
  (v : alloc.vec.Vec subfield.S2) (v1 : alloc.vec.Vec subfield.S2)
  (point : Std.U64) (iter : core.ops.range.Range Std.Usize)
  (row : alloc.vec.Vec subfield.S2) (half : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2) × Std.Usize) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done row)
  | some i =>
    let r ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice subfield.S2) v
        i
    let beta ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice subfield.S2)
        v1 i
    let half1 ← half / 2#usize
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut row)
    let s1 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE r
    let s2 ← subfield.S2.Insts.Aggregate_verifySubfieldFe.mul_k beta point
    let s3 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add r s2
    let s4 ← outer.opening.halve s half1 s1 s3
    let row1 := deref_mut_back s4
    ok (cont (iter1, row1, half1))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Fold}::of]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.Fold.of_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec subfield.S2)
  (v1 : alloc.vec.Vec subfield.S2) (point : Std.U64)
  (row : alloc.vec.Vec subfield.S2) (half : Std.Usize) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, row1, half1) => outer.opening.Fold.of_loop.body v v1 point
      iter1 row1 half1)
    (iter, row, half)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Fold}::of]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.Fold.of
  (self : outer.opening.Fold) (point : Std.U64)
  (row : alloc.vec.Vec subfield.S2) :
  Result subfield.S2
  := do
  let i := alloc.vec.Vec.len self.r
  let i1 ← 1#usize <<< i
  let row1 ←
    alloc.vec.Vec.resize subfield.S2.Insts.CoreCloneClone row i1
      subfield.S2.ZERO
  let half := alloc.vec.Vec.len row1
  let i2 := alloc.vec.Vec.len self.r
  let row2 ←
    outer.opening.Fold.of_loop { start := 0#usize, «end» := i2 } self.r
      self.beta point row1 half
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice subfield.S2) row2
    0#usize

/-- [aggregate_verify::outer::opening::first_term]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.first_term
  (fold : outer.opening.Fold) (table1 : Slice subfield.S2)
  (o : Slice subfield.S2) («at» : Slice Std.U64) (rest : Slice Std.U64) :
  Result subfield.S2
  := do
  let i := Slice.len rest
  let i1 ← i / 2#usize
  let i2 ← 1#usize + i1
  let row := alloc.vec.Vec.with_capacity subfield.S2 i2
  let row1 ← alloc.vec.Vec.push row subfield.S2.ZERO
  let row2 ← outer.opening.push_elements row1 rest
  let s ← outer.opening.encoded table1 «at»
  let s1 ← outer.opening.over o «at»
  let s2 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s s1
  let i3 ← Slice.index_usize «at» 0#usize
  let s3 ← outer.opening.Fold.of fold i3 row2
  subfield.S2.Insts.CoreOpsArithAddS2S2.add s2 s3

/-- [aggregate_verify::outer::opening::row_factors]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.row_factors_loop.body
  (iter : core.ops.range.Range Std.Usize) (p : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64 ×
    (alloc.vec.Vec Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out p
    let i ← field.kmul p p
    let p1 ← lift (p ^^^ i)
    ok (cont (iter1, p1, out1))

/-- [aggregate_verify::outer::opening::row_factors]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.row_factors_loop
  (iter : core.ops.range.Range Std.Usize) (p : Std.U64)
  (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, p1, out1) => outer.opening.row_factors_loop.body iter1 p1
      out1)
    (iter, p, out)

/-- [aggregate_verify::outer::opening::row_factors]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.row_factors
  (x : Std.U64) (n : Std.Usize) : Result (alloc.vec.Vec Std.U64) := do
  let p ← outer.points.omega x
  let i ← n + 1#usize
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 ← n + 1#usize
  outer.opening.row_factors_loop { start := 0#usize, «end» := i1 } p out

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Fold}::first_weight]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.Fold.first_weight_loop.body
  (v : alloc.vec.Vec subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (s : subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2)
    subfield.S2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done s)
  | some i =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice subfield.S2) v
        i
    let s2 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE s1
    let s3 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s s2
    ok (cont (iter1, s3))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Fold}::first_weight]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.Fold.first_weight_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec subfield.S2)
  (s : subfield.S2) :
  Result subfield.S2
  := do
  loop
    (fun (iter1, s1) => outer.opening.Fold.first_weight_loop.body v iter1 s1)
    (iter, s)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::Fold}::first_weight]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.Fold.first_weight
  (self : outer.opening.Fold) : Result subfield.S2 := do
  let i := alloc.vec.Vec.len self.r
  outer.opening.Fold.first_weight_loop { start := 0#usize, «end» := i } 
    self.r subfield.S2.ONE

/-- [aggregate_verify::outer::opening::last_rows]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.last_rows_loop.body
  (i : Std.Usize) (i1 : Std.Usize) (fold : outer.opening.Fold)
  (table1 : Slice subfield.S2) (o : Slice subfield.S2) (xs : Slice Std.U64)
  (scale : subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (tr : outer.rounds.Rounds) (rows : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × outer.rounds.Rounds ×
    (alloc.vec.Vec Std.U64)) ((core.result.Result (alloc.vec.Vec Std.U64)
    base.Error) × outer.rounds.Rounds))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (core.result.Result.Ok rows, tr))
  | some j =>
    let i2 ← i1 - 2#usize
    let (r, tr1) ← outer.rounds.Rounds.hint tr i2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i3 ← Slice.index_usize xs j
      let «at» ← outer.opening.row_factors i3 i
      let s := alloc.vec.Vec.deref «at»
      let s1 ← outer.opening.first_term fold table1 o s val
      let s2 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s1 scale
      let s3 ← lift (Array.to_slice s2)
      let rows1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 rows s3
      let rows2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU64 rows1 val
      ok (cont (iter1, tr1, rows2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U64) (core.convert.FromSame base.Error) residual
      ok (done (r1, tr1))

/-- [aggregate_verify::outer::opening::last_rows]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.last_rows_loop
  (iter : core.ops.range.Range Std.Usize) (tr : outer.rounds.Rounds)
  (i : Std.Usize) (i1 : Std.Usize) (fold : outer.opening.Fold)
  (table1 : Slice subfield.S2) (o : Slice subfield.S2) (xs : Slice Std.U64)
  (scale : subfield.S2) (rows : alloc.vec.Vec Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    outer.rounds.Rounds)
  := do
  loop
    (fun (iter1, tr1, rows1) => outer.opening.last_rows_loop.body i i1 fold
      table1 o xs scale iter1 tr1 rows1)
    (iter, tr, rows)

/-- [aggregate_verify::outer::opening::last_rows]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.last_rows
  (tr : outer.rounds.Rounds) (lv : outer.params.Level)
  (fold : outer.opening.Fold) (table1 : Slice subfield.S2)
  (o : Slice subfield.S2) (xs : Slice Std.U64) :
  Result ((core.result.Result (alloc.vec.Vec Std.U64) base.Error) ×
    outer.rounds.Rounds)
  := do
  let s ← outer.opening.Fold.first_weight fold
  let scale ← outer.embed.inverse s
  let i := Slice.len xs
  let i1 ← i * lv.words
  let rows := alloc.vec.Vec.with_capacity Std.U64 i1
  let i2 := Slice.len xs
  outer.opening.last_rows_loop { start := 0#usize, «end» := i2 } tr lv.n
    lv.words fold table1 o xs scale rows

/-- [aggregate_verify::outer::opening::least_from]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.least_from_loop.body
  (xs : Slice Std.U64) (floor : Std.U64)
  (iter : core.ops.range.Range Std.Usize) (least : Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.U64) Std.U64)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done least)
  | some q =>
    let i ← Slice.index_usize xs q
    if floor <= i
    then
      let i1 ← Slice.index_usize xs q
      if i1 < least
      then let least1 ← Slice.index_usize xs q
           ok (cont (iter1, least1))
      else ok (cont (iter1, least))
    else ok (cont (iter1, least))

/-- [aggregate_verify::outer::opening::least_from]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.least_from_loop
  (iter : core.ops.range.Range Std.Usize) (xs : Slice Std.U64)
  (floor : Std.U64) (least : Std.U64) :
  Result Std.U64
  := do
  loop
    (fun (iter1, least1) => outer.opening.least_from_loop.body xs floor iter1
      least1)
    (iter, least)

/-- [aggregate_verify::outer::opening::least_from]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.least_from
  (xs : Slice Std.U64) (floor : Std.U64) : Result Std.U64 := do
  let i := Slice.len xs
  outer.opening.least_from_loop { start := 0#usize, «end» := i } xs floor
    core.num.U64.MAX

/-- [aggregate_verify::outer::opening::distinct_rows]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.distinct_rows_loop.body
  (xs : Slice Std.U64) (out : alloc.vec.Vec Std.U64) (next : Std.U64) :
  Result (ControlFlow ((alloc.vec.Vec Std.U64) × Std.U64) (alloc.vec.Vec
    Std.U64))
  := do
  if next < core.num.U64.MAX
  then
    let out1 ← alloc.vec.Vec.push out next
    let i ← next + 1#u64
    let next1 ← outer.opening.least_from xs i
    ok (cont (out1, next1))
  else ok (done out)

/-- [aggregate_verify::outer::opening::distinct_rows]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.distinct_rows_loop
  (xs : Slice Std.U64) (out : alloc.vec.Vec Std.U64) (next : Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (out1, next1) => outer.opening.distinct_rows_loop.body xs out1 next1)
    (out, next)

/-- [aggregate_verify::outer::opening::distinct_rows]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.distinct_rows
  (xs : Slice Std.U64) : Result (alloc.vec.Vec Std.U64) := do
  let i := Slice.len xs
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let next ← outer.opening.least_from xs 0#u64
  outer.opening.distinct_rows_loop xs out next

/-- [aggregate_verify::outer::opening::query_rows]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.query_rows_loop.body
  (index : Slice Std.U64) (depth : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (xs : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done xs)
  | some q =>
    let i := Slice.len index
    let i1 ← q % i
    let i2 ← Slice.index_usize index i1
    let i3 := Slice.len index
    let i4 ← q / i3
    let i5 ← 32#usize * i4
    let i6 ← i2 >>> i5
    let i7 ← 1#u64 <<< depth
    let i8 ← i7 - 1#u64
    let i9 ← lift (i6 &&& i8)
    let xs1 ← alloc.vec.Vec.push xs i9
    ok (cont (iter1, xs1))

/-- [aggregate_verify::outer::opening::query_rows]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.query_rows_loop
  (iter : core.ops.range.Range Std.Usize) (index : Slice Std.U64)
  (depth : Std.Usize) (xs : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, xs1) => outer.opening.query_rows_loop.body index depth iter1
      xs1)
    (iter, xs)

/-- [aggregate_verify::outer::opening::query_rows]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.query_rows
  (index : Slice Std.U64) (t : Std.Usize) (depth : Std.Usize) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let xs := alloc.vec.Vec.with_capacity Std.U64 t
  outer.opening.query_rows_loop { start := 0#usize, «end» := t } index depth xs

/-- [aggregate_verify::outer::opening::drawn_words]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.drawn_words_loop.body
  (iter : core.ops.range.Range Std.Usize) (tr : outer.rounds.Rounds)
  (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × outer.rounds.Rounds ×
    (alloc.vec.Vec Std.U64)) (oracle.plain.Chain × (Slice Std.U64) × Std.Usize
    × Std.Usize × (Slice Std.U64) × (alloc.vec.Vec Std.U64)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    ok (done (tr.chain, tr.block, tr.block_bits, tr.taken, tr.rest, out))
  | some _ =>
    let (i, tr1) ← outer.rounds.Rounds.word tr
    let out1 ← alloc.vec.Vec.push out i
    ok (cont (iter1, tr1, out1))

/-- [aggregate_verify::outer::opening::drawn_words]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.drawn_words_loop
  (iter : core.ops.range.Range Std.Usize) (tr : outer.rounds.Rounds)
  (out : alloc.vec.Vec Std.U64) :
  Result (oracle.plain.Chain × (Slice Std.U64) × Std.Usize × Std.Usize × (Slice
    Std.U64) × (alloc.vec.Vec Std.U64))
  := do
  loop
    (fun (iter1, tr1, out1) => outer.opening.drawn_words_loop.body iter1 tr1
      out1)
    (iter, tr, out)

/-- [aggregate_verify::outer::opening::drawn_words]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.drawn_words
  (tr : outer.rounds.Rounds) (n : Std.Usize) :
  Result ((alloc.vec.Vec Std.U64) × outer.rounds.Rounds)
  := do
  let out := alloc.vec.Vec.with_capacity Std.U64 n
  let (c, s, i, i1, s1, out1) ←
    outer.opening.drawn_words_loop { start := 0#usize, «end» := n } tr out
  ok (out1,
    { chain := c, block := s, block_bits := i, taken := i1, rest := s1 })

/-- [aggregate_verify::outer::opening::over_at]: loop body 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.over_at_loop0_loop0.body
  (s : Slice subfield.S2) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (basis : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done basis)
  | some i =>
    let s1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice subfield.S2)
        basis i
    let s2 ← Slice.index_usize s b
    let s3 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s1 s2
    let basis1 ← alloc.vec.Vec.push basis s3
    ok (cont (iter1, basis1))

/-- [aggregate_verify::outer::opening::over_at]: loop 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.over_at_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice subfield.S2)
  (basis : alloc.vec.Vec subfield.S2) (b : Std.Usize) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, basis1) => outer.opening.over_at_loop0_loop0.body s b iter1
      basis1)
    (iter, basis)

/-- [aggregate_verify::outer::opening::over_at]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.over_at_loop0.body
  (s : Slice subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (basis : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done basis)
  | some b =>
    let i := alloc.vec.Vec.len basis
    let basis1 ←
      outer.opening.over_at_loop0_loop0 { start := 0#usize, «end» := i } s
        basis b
    ok (cont (iter1, basis1))

/-- [aggregate_verify::outer::opening::over_at]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.over_at_loop0
  (iter : core.ops.range.Range Std.Usize) (s : Slice subfield.S2)
  (basis : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, basis1) => outer.opening.over_at_loop0.body s iter1 basis1)
    (iter, basis)

/-- [aggregate_verify::outer::opening::over_at]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.over_at
  (o : Slice subfield.S2) (s : Slice subfield.S2) : Result subfield.S2 := do
  let i := Slice.len o
  let bits ← outer.opening.index_bits i
  let i1 ← 1#usize <<< bits
  let basis := alloc.vec.Vec.with_capacity subfield.S2 i1
  let i2 := Slice.len s
  let i3 ← i2 - 1#usize
  let s1 ← Slice.index_usize s i3
  let basis1 ← alloc.vec.Vec.push basis s1
  let i4 := Slice.len s
  let i5 ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize bits i4
  let basis2 ←
    outer.opening.over_at_loop0 { start := 0#usize, «end» := i5 } s basis1
  let s2 := alloc.vec.Vec.deref basis2
  outer.embed.dot o s2

/-- [aggregate_verify::outer::opening::factors]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.factors_loop.body
  (iter : core.ops.range.Range Std.Usize) (s : subfield.S2)
  (out : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2 ×
    (alloc.vec.Vec subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some _ =>
    let out1 ← alloc.vec.Vec.push out s
    let s1 ← subfield.S2.Insts.Aggregate_verifySubfieldFe.sq s
    let s2 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s1 s
    ok (cont (iter1, s2, out1))

/-- [aggregate_verify::outer::opening::factors]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.factors_loop
  (iter : core.ops.range.Range Std.Usize) (s : subfield.S2)
  (out : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, s1, out1) => outer.opening.factors_loop.body iter1 s1 out1)
    (iter, s, out)

/-- [aggregate_verify::outer::opening::factors]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.factors
  (z : subfield.S2) (n : Std.Usize) : Result (alloc.vec.Vec subfield.S2) := do
  let i ← n + 1#usize
  let out := alloc.vec.Vec.with_capacity subfield.S2 i
  let i1 ← n + 1#usize
  outer.opening.factors_loop { start := 0#usize, «end» := i1 } z out

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::close]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.State.close_loop.body
  (v : alloc.vec.Vec outer.opening.Merged) (n : Std.Usize)
  (o : Slice subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (s : subfield.S2)
  (samples : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2 ×
    (alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2)))) (subfield.S2 ×
    (alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (s, samples))
  | some i =>
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        outer.opening.Merged) v i
    let m1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        outer.opening.Merged) v i
    let s1 ← outer.opening.factors m1.z n
    let s2 := alloc.vec.Vec.deref s1
    let s3 ← outer.opening.over_at o s2
    let s4 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul m.g s3
    let s5 ← subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign s s4
    let samples1 ← alloc.vec.Vec.push samples (m.g, s1)
    ok (cont (iter1, s5, samples1))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::close]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.State.close_loop
  (iter : core.ops.range.Range Std.Usize) (s : subfield.S2)
  (v : alloc.vec.Vec outer.opening.Merged) (n : Std.Usize)
  (o : Slice subfield.S2)
  (samples : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2))) :
  Result (subfield.S2 × (alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec
    subfield.S2))))
  := do
  loop
    (fun (iter1, s1, samples1) => outer.opening.State.close_loop.body v n o
      iter1 s1 samples1)
    (iter, s, samples)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::close]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.State.close
  (self : outer.opening.State) (n : Std.Usize) (o : Slice subfield.S2) :
  Result ((alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec subfield.S2))) ×
    outer.opening.State)
  := do
  let i := alloc.vec.Vec.len self.merged
  let samples :=
    alloc.vec.Vec.with_capacity (subfield.S2 × (alloc.vec.Vec subfield.S2)) i
  let i1 := alloc.vec.Vec.len self.merged
  let (s, samples1) ←
    outer.opening.State.close_loop { start := 0#usize, «end» := i1 } 
      self.claim self.merged n o samples
  ok (samples1,
    { self with claim := s, merged := (alloc.vec.Vec.new outer.opening.Merged)
    })

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::merge]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.State.merge_loop.body
  (coins : Slice subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec outer.opening.Merged) (p : outer.opening.Points) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    outer.opening.Merged) × outer.opening.Points) ((alloc.vec.Vec
    outer.opening.Merged) × outer.opening.Points))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, p))
  | some s =>
    let a ← Array.index_usize p s
    let z ← Array.index_usize a 0#usize
    let a1 ← Array.index_usize p s
    let y ← Array.index_usize a1 1#usize
    let s1 ← Slice.index_usize coins s
    let v1 ← alloc.vec.Vec.push v ({ g := s1, z, y } : outer.opening.Merged)
    ok (cont (iter1, v1, p))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::merge]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.State.merge_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec outer.opening.Merged) (p : outer.opening.Points)
  (coins : Slice subfield.S2) :
  Result ((alloc.vec.Vec outer.opening.Merged) × outer.opening.Points)
  := do
  loop
    (fun (iter1, v1, p1) => outer.opening.State.merge_loop.body coins iter1 v1
      p1)
    (iter, v, p)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::merge]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.State.merge
  (self : outer.opening.State) (coins : Slice subfield.S2) :
  Result outer.opening.State
  := do
  let s ← lift (Array.to_slice self.served.values)
  let s1 ← outer.embed.dot coins s
  let s2 ← subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign self.claim s1
  let (v, p) ←
    outer.opening.State.merge_loop
      { start := 0#usize, «end» := outer.params.SAMPLES } self.merged
      self.served.points coins
  ok
    {
      self
        with
        claim := s2, merged := v, served := { self.served with points := p }
    }

/-- [aggregate_verify::outer::opening::queries]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.queries
  (tr : outer.rounds.Rounds) (lv : outer.params.Level) (coins : Std.Usize)
  (o : Slice subfield.S2) (st : outer.opening.State) :
  Result ((core.result.Result outer.opening.Queries base.Error) ×
    outer.rounds.Rounds × outer.opening.State)
  := do
  let (r, tr1) ← outer.rounds.Rounds.nonce tr lv.gq
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← core.num.Usize.div_ceil lv.t 2#usize
    let (index, tr2) ← outer.opening.drawn_words tr1 i
    if lv.k = 0#usize
    then ok (core.result.Result.Err base.Error.Encoding, tr2, st)
    else
      let (v, tr3) ← outer.rounds.Rounds.chals tr2 outer.params.SAMPLES
      let s := alloc.vec.Vec.deref v
      let st1 ← outer.opening.State.merge st s
      let (coins1, tr4) ← outer.rounds.Rounds.chals tr3 coins
      let (samples, st2) ← outer.opening.State.close st1 lv.n o
      let s1 := alloc.vec.Vec.deref index
      let xs ← outer.opening.query_rows s1 lv.t lv.depth
      let s2 := alloc.vec.Vec.deref xs
      let distinct ← outer.opening.distinct_rows s2
      ok (core.result.Result.Ok { xs, distinct, coins := coins1, samples },
        tr4, st2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.opening.Queries (core.convert.FromSame base.Error) residual
    ok (r1, tr1, st)

/-- [aggregate_verify::outer::opening::last_level]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.last_level
  (tr : outer.rounds.Rounds) (i : Std.Usize) (lv : outer.params.Level)
  (root : Array Std.U64 4#usize) (fold : outer.opening.Fold)
  (st : outer.opening.State) :
  Result ((core.result.Result (alloc.vec.Vec subfield.S2) base.Error) ×
    outer.rounds.Rounds × outer.opening.State)
  := do
  let i1 ← 1#usize <<< lv.n
  let (r, tr1) ← outer.rounds.Rounds.list tr i1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← outer.rounds.Rounds.read_n tr1 lv.k
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref val1
      let (r2, tr3, st1) ← outer.opening.queries tr2 lv 0#usize s st
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s1 := alloc.vec.Vec.deref val
        let s2 := alloc.vec.Vec.deref val1
        let s3 := alloc.vec.Vec.deref val2.distinct
        let (r3, tr4) ← outer.opening.last_rows tr3 lv fold s1 s2 s3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s4 := alloc.vec.Vec.deref val2.distinct
          let s5 := alloc.vec.Vec.deref val3
          let (r4, tr5) ←
            outer.rounds.Rounds.climb tr4 (i, lv.depth) s4 (s5, lv.words) root
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v ←
              alloc.vec.Vec.push st1.batched
                ({
                   n := lv.n,
                   samples := val2.samples,
                   queries :=
                     (alloc.vec.Vec.new
                       (subfield.S2
                       ×
                       (alloc.vec.Vec
                       Std.U64)))
                 } : outer.opening.Batched)
            ok (core.result.Result.Ok val, tr5, { st1 with batched := v })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
                residual
            ok (r5, tr5, st1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
              residual
          ok (r4, tr4, st1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
            residual
        ok (r3, tr3, st1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
          residual
      ok (r2, tr2, st)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error) residual
    ok (r1, tr1, st)

/-- [aggregate_verify::outer::opening::place]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.place_loop.body
  (rising : Slice Std.U64) (x : Std.U64) (j : Std.Usize) :
  Result (ControlFlow Std.Usize Std.Usize)
  := do
  let i := Slice.len rising
  if j < i
  then
    let i1 ← Slice.index_usize rising j
    if i1 < x
    then let j1 ← j + 1#usize
         ok (cont j1)
    else ok (done j)
  else ok (done j)

/-- [aggregate_verify::outer::opening::place]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.place_loop
  (rising : Slice Std.U64) (x : Std.U64) (j : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun j1 => outer.opening.place_loop.body rising x j1)
    j

/-- [aggregate_verify::outer::opening::place]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.opening.place
  (rising : Slice Std.U64) (x : Std.U64) : Result Std.Usize := do
  outer.opening.place_loop rising x 0#usize

/-- [aggregate_verify::outer::opening::row_elements]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.row_elements_loop.body
  (row : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some j =>
    let i ← Slice.index_usize row j
    let out1 ←
      alloc.vec.Vec.push out (Array.make 2#usize [ i, 0#u64 ] : Array Std.U64
        2#usize)
    ok (cont (iter1, out1))

/-- [aggregate_verify::outer::opening::row_elements]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.row_elements_loop
  (iter : core.ops.range.Range Std.Usize) (row : Slice Std.U64)
  (out : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, out1) => outer.opening.row_elements_loop.body row iter1 out1)
    (iter, out)

/-- [aggregate_verify::outer::opening::row_elements]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.row_elements
  (row : Slice Std.U64) (first_level : Bool) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  let i := Slice.len row
  let out := alloc.vec.Vec.with_capacity subfield.S2 i
  if first_level
  then
    let i1 := Slice.len row
    outer.opening.row_elements_loop { start := 0#usize, «end» := i1 } row out
  else outer.opening.push_elements out row

/-- [aggregate_verify::outer::opening::query_values]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.query_values_loop.body
  (first_level : Bool) (lv : outer.params.Level) (fold : outer.opening.Fold)
  (o : Slice subfield.S2) (v : alloc.vec.Vec Std.U64)
  (v1 : alloc.vec.Vec Std.U64) (v2 : alloc.vec.Vec subfield.S2)
  (rows : Slice Std.U64) (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec subfield.S2)
  (queries : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec Std.U64))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2) × (alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec Std.U64))))
    ((alloc.vec.Vec subfield.S2) × (alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec
    Std.U64)))))
  := do
  let (o1, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o1 with
  | none => ok (done (values, queries))
  | some h =>
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v h
    let «at» ← outer.opening.row_factors i lv.n
    let s := alloc.vec.Vec.deref v1
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) v h
    let i2 ← outer.opening.place s i1
    let «from» ← i2 * lv.words
    let i3 ← «from» + lv.words
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U64) rows { start := «from», «end» := i3 }
    let row ← outer.opening.row_elements s1 first_level
    let i4 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) «at»
        0#usize
    let s2 ← outer.opening.Fold.of fold i4 row
    let s3 := alloc.vec.Vec.deref «at»
    let s4 ← outer.opening.over o s3
    let s5 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s2 s4
    let values1 ← alloc.vec.Vec.push values s5
    let s6 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice subfield.S2)
        v2 h
    let queries1 ← alloc.vec.Vec.push queries (s6, «at»)
    ok (cont (iter1, values1, queries1))

/-- [aggregate_verify::outer::opening::query_values]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.query_values_loop
  (iter : core.ops.range.Range Std.Usize) (first_level : Bool)
  (lv : outer.params.Level) (fold : outer.opening.Fold) (o : Slice subfield.S2)
  (v : alloc.vec.Vec Std.U64) (v1 : alloc.vec.Vec Std.U64)
  (v2 : alloc.vec.Vec subfield.S2) (rows : Slice Std.U64)
  (values : alloc.vec.Vec subfield.S2)
  (queries : alloc.vec.Vec (subfield.S2 × (alloc.vec.Vec Std.U64))) :
  Result ((alloc.vec.Vec subfield.S2) × (alloc.vec.Vec (subfield.S2 ×
    (alloc.vec.Vec Std.U64))))
  := do
  loop
    (fun (iter1, values1, queries1) => outer.opening.query_values_loop.body
      first_level lv fold o v v1 v2 rows iter1 values1 queries1)
    (iter, values, queries)

/-- [aggregate_verify::outer::opening::query_values]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.query_values
  (first_level : Bool) (lv : outer.params.Level) (fold : outer.opening.Fold)
  (o : Slice subfield.S2) (q : outer.opening.Queries) (rows : Slice Std.U64) :
  Result ((alloc.vec.Vec subfield.S2) × (alloc.vec.Vec (subfield.S2 ×
    (alloc.vec.Vec Std.U64))))
  := do
  let i := alloc.vec.Vec.len q.xs
  let values := alloc.vec.Vec.with_capacity subfield.S2 i
  let i1 := alloc.vec.Vec.len q.xs
  let queries :=
    alloc.vec.Vec.with_capacity (subfield.S2 × (alloc.vec.Vec Std.U64)) i1
  let i2 := alloc.vec.Vec.len q.xs
  outer.opening.query_values_loop { start := 0#usize, «end» := i2 } first_level
    lv fold o q.xs q.distinct q.coins rows values queries

/-- [aggregate_verify::outer::opening::inner_level]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.inner_level
  (tr : outer.rounds.Rounds) (i : Std.Usize) (lv : outer.params.Level)
  (root : Array Std.U64 4#usize) (fold : outer.opening.Fold)
  (st : outer.opening.State) :
  Result ((core.result.Result (Array Std.U64 4#usize) base.Error) ×
    outer.rounds.Rounds × outer.opening.State)
  := do
  let (r, tr1) ← outer.rounds.Rounds.digest tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← outer.rounds.Rounds.read_n tr1 lv.k
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r2, tr3) ← outer.opening.Points.draw tr2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (r3, tr4) ← outer.opening.halves tr3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s := alloc.vec.Vec.deref val1
          let (r4, tr5, st1) ←
            outer.opening.queries tr4 lv lv.t s
              { st with ahead := val2, sent := val3 }
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let i1 := alloc.vec.Vec.len val4.distinct
            let i2 ← i1 * lv.words
            let (r5, tr6) ← outer.rounds.Rounds.hint tr5 i2
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val5 =>
              let s1 := alloc.vec.Vec.deref val4.distinct
              let (r6, tr7) ←
                outer.rounds.Rounds.climb tr6 (i, lv.depth) s1 (val5, 
                  lv.words) root
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let s2 := alloc.vec.Vec.deref val1
                let (values, queries) ←
                  outer.opening.query_values (i = 0#usize) lv fold s2 val4 val5
                let s3 := alloc.vec.Vec.deref val4.coins
                let s4 := alloc.vec.Vec.deref values
                let s5 ← outer.embed.dot s3 s4
                let s6 ←
                  subfield.S2.Insts.CoreOpsArithAddAssignS2.add_assign
                    st1.claim s5
                let v ←
                  alloc.vec.Vec.push st1.batched
                    ({ n := lv.n, samples := val4.samples, queries } :
                    outer.opening.Batched)
                ok (core.result.Result.Ok val, tr7,
                  { st1 with claim := s6, batched := v })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (Array Std.U64 4#usize) (core.convert.FromSame base.Error)
                    residual
                ok (r7, tr7, st1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (Array Std.U64 4#usize) (core.convert.FromSame base.Error)
                  residual
              ok (r6, tr6, st1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (Array Std.U64 4#usize) (core.convert.FromSame base.Error)
                residual
            ok (r5, tr5, st1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Array Std.U64 4#usize) (core.convert.FromSame base.Error)
              residual
          ok (r4, tr4, { st with ahead := val2 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (Array Std.U64 4#usize) (core.convert.FromSame base.Error) residual
        ok (r3, tr3, st)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Array Std.U64 4#usize) (core.convert.FromSame base.Error) residual
      ok (r2, tr2, st)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Array Std.U64 4#usize) (core.convert.FromSame base.Error) residual
    ok (r1, tr1, st)

/-- [aggregate_verify::outer::opening::squared]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.squared_loop.body
  (iter : core.ops.range.Range Std.Usize) (y : subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × subfield.S2)
    subfield.S2)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done y)
  | some _ =>
    let y1 ← subfield.S2.Insts.Aggregate_verifySubfieldFe.sq y
    ok (cont (iter1, y1))

/-- [aggregate_verify::outer::opening::squared]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.squared_loop
  (iter : core.ops.range.Range Std.Usize) (y : subfield.S2) :
  Result subfield.S2
  := do
  loop
    (fun (iter1, y1) => outer.opening.squared_loop.body iter1 y1)
    (iter, y)

/-- [aggregate_verify::outer::opening::squared]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.opening.squared
  (y : subfield.S2) (c : Std.Usize) : Result subfield.S2 := do
  outer.opening.squared_loop { start := 0#usize, «end» := c } y

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::fold]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.State.fold_loop0.body
  (c : Std.Usize) (r : subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec outer.opening.Merged) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    outer.opening.Merged)) (alloc.vec.Vec outer.opening.Merged))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let m ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        outer.opening.Merged) v i
    let s ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE r
    let m1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        outer.opening.Merged) v i
    let s1 ← outer.opening.squared m1.y c
    let s2 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r s1
    let s3 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s s2
    let s4 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul m.g s3
    let (m2, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        outer.opening.Merged) v i
    let v1 := index_mut_back { m2 with g := s4 }
    ok (cont (iter1, v1))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::fold]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.State.fold_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec outer.opening.Merged) (c : Std.Usize) (r : subfield.S2) :
  Result (alloc.vec.Vec outer.opening.Merged)
  := do
  loop
    (fun (iter1, v1) => outer.opening.State.fold_loop0.body c r iter1 v1)
    (iter, v)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::fold]: loop body 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.State.fold_loop1.body
  (a : Array (Array subfield.S2 2#usize) 5#usize) (r : subfield.S2)
  (beta : subfield.S2) (iter : core.ops.range.Range Std.Usize)
  (p : outer.opening.Points) (s : outer.opening.Served) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × outer.opening.Points
    × outer.opening.Served) (outer.opening.Points × outer.opening.Served))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, s))
  | some s1 =>
    let a1 ← Array.index_usize p s1
    let z ← Array.index_usize a1 0#usize
    let a2 ← Array.index_usize a s1
    let b1 ← Array.index_usize a2 0#usize
    let b2 ← Array.index_usize a2 1#usize
    let s2 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add subfield.S2.ONE r
    let s3 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s2 b1
    let s4 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul beta z
    let s5 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add r s4
    let s6 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul s5 b2
    let s7 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s3 s6
    let a3 ← Array.update s.values s1 s7
    ok (cont (iter1, p, { s with values := a3 }))

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::fold]: loop 1:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.State.fold_loop1
  (iter : core.ops.range.Range Std.Usize) (p : outer.opening.Points)
  (a : Array (Array subfield.S2 2#usize) 5#usize) (s : outer.opening.Served)
  (r : subfield.S2) (beta : subfield.S2) :
  Result (outer.opening.Points × outer.opening.Served)
  := do
  loop
    (fun (iter1, p1, s1) => outer.opening.State.fold_loop1.body a r beta iter1
      p1 s1)
    (iter, p, s)

/-- [aggregate_verify::outer::opening::{aggregate_verify::outer::opening::State}::fold]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.State.fold
  (self : outer.opening.State) (c : Std.Usize) (a : Array subfield.S2 4#usize)
  (r : subfield.S2) (beta : subfield.S2) :
  Result outer.opening.State
  := do
  let c0 ← Array.index_usize a 0#usize
  let c2 ← Array.index_usize a 1#usize
  let e0 ← Array.index_usize a 2#usize
  let e1 ← Array.index_usize a 3#usize
  let s ← subfield.S2.Insts.CoreOpsArithAddS2S2.add self.claim c2
  let s1 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r c2
  let s2 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s s1
  let s3 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r s2
  let s4 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add c0 s3
  let s5 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add e0 e1
  let s6 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul r s5
  let s7 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add e0 s6
  let s8 ← subfield.S2.Insts.CoreOpsArithMulS2S2.mul beta s7
  let s9 ← subfield.S2.Insts.CoreOpsArithAddS2S2.add s4 s8
  let i := alloc.vec.Vec.len self.merged
  let v ←
    outer.opening.State.fold_loop0 { start := 0#usize, «end» := i } self.merged
      c r
  let (p, s10) ←
    outer.opening.State.fold_loop1
      { start := 0#usize, «end» := outer.params.SAMPLES } self.ahead 
      self.sent self.served r beta
  let v1 ← alloc.vec.Vec.push self.drawn r
  ok
    {
      self
        with
        claim := s9,
        drawn := v1,
        merged := v,
        ahead := p,
        served := { s10 with points := p }
    }

/-- [aggregate_verify::outer::opening::fold_round]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.fold_round
  (tr : outer.rounds.Rounds) (c : Std.Usize) (st : outer.opening.State) :
  Result ((core.result.Result (subfield.S2 × subfield.S2) base.Error) ×
    outer.rounds.Rounds × outer.opening.State)
  := do
  let (r, tr1) ← outer.rounds.Rounds.read 4#usize tr
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, tr2) ← outer.rounds.Rounds.pow tr1 4#u32
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, tr3) ← outer.rounds.Rounds.chal tr2
      let (beta, tr4) ← outer.rounds.Rounds.chal tr3
      let b ←
        core.cmp.PartialEq.ne.trait_default
          subfield.S2.Insts.CoreCmpPartialEqS2 r2 subfield.S2.ONE
      let r3 ← base.check b base.Check.FoldOne
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let st1 ← outer.opening.State.fold st c val r2 beta
        if c > 0#usize
        then
          let (r4, tr5) ← outer.opening.Points.draw tr4
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let (r5, tr6) ← outer.opening.halves tr5
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let (r6, tr7) ← outer.rounds.Rounds.pow tr6 1#u32
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let (v, tr8) ←
                  outer.rounds.Rounds.chals tr7 outer.params.SAMPLES
                let s := alloc.vec.Vec.deref v
                let st2 ←
                  outer.opening.State.merge
                    { st1 with ahead := val1, sent := val2 } s
                ok (core.result.Result.Ok (r2, beta), tr8, st2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r7 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (subfield.S2 × subfield.S2) (core.convert.FromSame
                    base.Error) residual
                ok (r7, tr7, { st1 with ahead := val1, sent := val2 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (subfield.S2 × subfield.S2) (core.convert.FromSame
                  base.Error) residual
              ok (r6, tr6, { st1 with ahead := val1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (subfield.S2 × subfield.S2) (core.convert.FromSame base.Error)
                residual
            ok (r5, tr5, st1)
        else ok (core.result.Result.Ok (r2, beta), tr4, st1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (subfield.S2 × subfield.S2) (core.convert.FromSame base.Error)
            residual
        ok (r4, tr4, st)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (subfield.S2 × subfield.S2) (core.convert.FromSame base.Error)
          residual
      ok (r2, tr2, st)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (subfield.S2 × subfield.S2) (core.convert.FromSame base.Error) residual
    ok (r1, tr1, st)

/-- [aggregate_verify::outer::opening::folds]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.folds_loop.body
  (tr : outer.rounds.Rounds) (st : outer.opening.State)
  (v : alloc.vec.Vec subfield.S2) (v1 : alloc.vec.Vec subfield.S2)
  (c : Std.Usize) :
  Result (ControlFlow (outer.rounds.Rounds × outer.opening.State ×
    (alloc.vec.Vec subfield.S2) × (alloc.vec.Vec subfield.S2) × Std.Usize)
    ((core.result.Result outer.opening.Fold base.Error) × outer.rounds.Rounds ×
    outer.opening.State))
  := do
  if c > 0#usize
  then
    let c1 ← c - 1#usize
    let (r, tr1, st1) ← outer.opening.fold_round tr c1 st
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, beta) := val
      let v2 ← alloc.vec.Vec.push v r1
      let v3 ← alloc.vec.Vec.push v1 beta
      ok (cont (tr1, st1, v2, v3, c1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          outer.opening.Fold (core.convert.FromSame base.Error) residual
      ok (done (r1, tr1, st1))
  else ok (done (core.result.Result.Ok { r := v, beta := v1 }, tr, st))

/-- [aggregate_verify::outer::opening::folds]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.folds_loop
  (tr : outer.rounds.Rounds) (st : outer.opening.State)
  (v : alloc.vec.Vec subfield.S2) (v1 : alloc.vec.Vec subfield.S2)
  (c : Std.Usize) :
  Result ((core.result.Result outer.opening.Fold base.Error) ×
    outer.rounds.Rounds × outer.opening.State)
  := do
  loop
    (fun (tr1, st1, v2, v3, c1) => outer.opening.folds_loop.body tr1 st1 v2 v3
      c1)
    (tr, st, v, v1, c)

/-- [aggregate_verify::outer::opening::folds]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.opening.folds
  (tr : outer.rounds.Rounds) (k : Std.Usize) (st : outer.opening.State) :
  Result ((core.result.Result outer.opening.Fold base.Error) ×
    outer.rounds.Rounds × outer.opening.State)
  := do
  outer.opening.folds_loop tr st (alloc.vec.Vec.new subfield.S2)
    (alloc.vec.Vec.new subfield.S2) k

/-- [aggregate_verify::outer::opening::levels_in_turn]: loop body 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.opening.levels_in_turn_loop.body
  (levels : Slice outer.params.Level) (iter : core.ops.range.Range Std.Usize)
  (tr : outer.rounds.Rounds) (root : Array Std.U64 4#usize)
  (st : outer.opening.State) (table1 : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × outer.rounds.Rounds ×
    (Array Std.U64 4#usize) × outer.opening.State × (alloc.vec.Vec
    subfield.S2)) ((core.result.Result (alloc.vec.Vec subfield.S2) base.Error)
    × outer.rounds.Rounds × outer.opening.State))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok table1, tr, st))
  | some i =>
    let l ← Slice.index_usize levels i
    let (r, tr1, st1) ← outer.opening.folds tr l.k st
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i1 ← i + 1#usize
      let i2 := Slice.len levels
      if i1 = i2
      then
        let l1 ← Slice.index_usize levels i
        let (r1, tr2, st2) ← outer.opening.last_level tr1 i l1 root val st1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (cont (iter1, tr2, root, st2, val1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
              residual
          ok (done (r2, tr2, st2))
      else
        let l1 ← Slice.index_usize levels i
        let (r1, tr2, st2) ← outer.opening.inner_level tr1 i l1 root val st1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          ok (cont (iter1, tr2, val1, st2, table1))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
              residual
          ok (done (r2, tr2, st2))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec subfield.S2) (core.convert.FromSame base.Error)
          residual
      ok (done (r1, tr1, st1))

/-- [aggregate_verify::outer::opening::levels_in_turn]: loop 0:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.opening.levels_in_turn_loop
  (iter : core.ops.range.Range Std.Usize) (tr : outer.rounds.Rounds)
  (levels : Slice outer.params.Level) (root : Array Std.U64 4#usize)
  (st : outer.opening.State) (table1 : alloc.vec.Vec subfield.S2) :
  Result ((core.result.Result (alloc.vec.Vec subfield.S2) base.Error) ×
    outer.rounds.Rounds × outer.opening.State)
  := do
  loop
    (fun (iter1, tr1, root1, st1, table2) =>
      outer.opening.levels_in_turn_loop.body levels iter1 tr1 root1 st1 table2)
    (iter, tr, root, st, table1)

/-- [aggregate_verify::outer::opening::levels_in_turn]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.levels_in_turn
  (tr : outer.rounds.Rounds) (levels : Slice outer.params.Level)
  (root : Array Std.U64 4#usize) (st : outer.opening.State) :
  Result ((core.result.Result (alloc.vec.Vec subfield.S2) base.Error) ×
    outer.rounds.Rounds × outer.opening.State)
  := do
  let i := Slice.len levels
  outer.opening.levels_in_turn_loop { start := 0#usize, «end» := i } tr levels
    root st (alloc.vec.Vec.new subfield.S2)

/-- [aggregate_verify::outer::opening::rounds]:
    Source: 'aggregate/verify/src/outer/opening.rs' -/
def _root_.aggregate_verify.outer.opening.rounds
  (tr : outer.rounds.Rounds) (levels : Slice outer.params.Level)
  (root : Array Std.U64 4#usize) (claim : subfield.S2)
  (p : (outer.opening.Points × (Array (Array subfield.S2 2#usize) 5#usize))) :
  Result ((core.result.Result outer.opening.Opened base.Error) ×
    outer.rounds.Rounds)
  := do
  let (ahead, sent) := p
  let a := Array.repeat 5#usize subfield.S2.ZERO
  let (r, tr1, st) ←
    outer.opening.levels_in_turn tr levels root
      {
        claim,
        drawn := (alloc.vec.Vec.new subfield.S2),
        merged := (alloc.vec.Vec.new outer.opening.Merged),
        batched := (alloc.vec.Vec.new outer.opening.Batched),
        ahead := ahead,
        sent,
        served := { points := ahead, values := a }
      }
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← core.slice.Slice.is_empty levels
    let n ←
      if b
      then ok 0#usize
      else
        do
        let i := Slice.len levels
        let i1 ← i - 1#usize
        let l ← Slice.index_usize levels i1
        ok l.n
    let (r1, tr2, st1) ← outer.opening.final_rounds tr1 n st
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut st1.drawn)
      let s1 ← lift (core.slice.Slice.reverse s)
      let v := deref_mut_back s1
      ok (core.result.Result.Ok
        {
          point := v,
          claim := st1.claim,
          batched := st1.batched,
          table := val,
          n
        }, tr2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          outer.opening.Opened (core.convert.FromSame base.Error) residual
      ok (r2, tr2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.opening.Opened (core.convert.FromSame base.Error) residual
    ok (r1, tr1)

end aggregate_verify
