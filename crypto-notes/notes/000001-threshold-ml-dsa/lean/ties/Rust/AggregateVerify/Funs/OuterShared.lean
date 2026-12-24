-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Funs.Lib
import Rust.AggregateVerify.Funs.OuterEmbed
import Rust.AggregateVerify.Funs.OuterOpening
import Rust.AggregateVerify.Funs.OuterParams
import Rust.AggregateVerify.Funs.OuterRounds
import Rust.AggregateVerify.Funs.OuterSteps
import Rust.AggregateVerify.Funs.Subfield
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Lib
import Rust.AggregateVerify.Types.OuterParams
import Rust.AggregateVerify.Types.OuterRounds
import Rust.AggregateVerify.Types.OuterShared
import Rust.AggregateVerify.Types.Subfield
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::outer::rounds::{aggregate_verify::outer::rounds::Rounds<'a>}::holds_nonce]:
    Source: 'aggregate/verify/src/outer/rounds.rs' -/
def _root_.aggregate_verify.outer.rounds.Rounds.holds_nonce
  (self : outer.rounds.Rounds) (grind : Std.U32) : Result Bool := do
  let i ← outer.params.nonce_width grind
  let i1 ← lift (UScalar.cast .Usize i)
  let i2 ← self.taken + i1
  let i3 := Slice.len self.block
  let i4 ← 64#usize * i3
  ok (i2 <= i4)

/-- [aggregate_verify::outer::shared::{impl core::convert::From<aggregate_verify::base::Error> for aggregate_verify::outer::shared::Failed}::from]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Failed.Insts.CoreConvertFromError.from
  (e : base.Error) : Result outer.shared.Failed := do
  match e with
  | base.Error.Encoding => ok outer.shared.Failed.Shape
  | base.Error.Length => ok outer.shared.Failed.Length
  | base.Error.Check c => ok (outer.shared.Failed.Check c)

/-- Trait implementation: [aggregate_verify::outer::shared::{impl core::convert::From<aggregate_verify::base::Error> for aggregate_verify::outer::shared::Failed}]
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[reducible]
def _root_.aggregate_verify.outer.shared.Failed.Insts.CoreConvertFromError : core.convert.From
  outer.shared.Failed base.Error := {
  «from» := outer.shared.Failed.Insts.CoreConvertFromError.from
}

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Transcript<'a>}::new]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Transcript.new
  («class» : Std.U8) (known : Slice Std.U64) (nonce_bits : Std.Usize)
  (proof : Slice Std.U64) :
  Result (core.result.Result outer.shared.Transcript outer.shared.Failed)
  := do
  let a ← outer.steps.key_of «class» known
  let r ← outer.rounds.Rounds.keyed a «class» nonce_bits proof
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue r1 =>
    let tr ← outer.rounds.Rounds.absorb r1 known
    ok (core.result.Result.Ok tr)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      outer.shared.Transcript outer.shared.Failed.Insts.CoreConvertFromError
      residual

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Transcript<'a>}::absorb]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Transcript.absorb
  (self : outer.shared.Transcript) (w : Slice Std.U64) :
  Result outer.shared.Transcript
  := do
  let r ← outer.rounds.Rounds.absorb self w
  ok r

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Transcript<'a>}::hint]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Transcript.hint
  (self : outer.shared.Transcript) (n : Std.Usize) :
  Result ((core.result.Result (Slice Std.U64) outer.shared.Failed) ×
    outer.shared.Transcript)
  := do
  let (r, r1) ← outer.rounds.Rounds.hint self n
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val, r1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Slice Std.U64) outer.shared.Failed.Insts.CoreConvertFromError residual
    ok (r2, r1)

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Transcript<'a>}::word]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Transcript.word
  (self : outer.shared.Transcript) :
  Result (Std.U64 × outer.shared.Transcript)
  := do
  let (i, r) ← outer.rounds.Rounds.word self
  ok (i, r)

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Transcript<'a>}::nonce]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Transcript.nonce
  (self : outer.shared.Transcript) (grind : Std.U32) :
  Result ((core.result.Result Unit outer.shared.Failed) ×
    outer.shared.Transcript)
  := do
  let i ← core.convert.IntoFrom.into core.convert.FromU64U32 grind
  let r ← outer.params.grinding i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let b ← outer.rounds.Rounds.holds_nonce self val
    let r1 ← base.demand b outer.shared.Failed.Shape
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, r3) ← outer.rounds.Rounds.nonce self val
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        ok (core.result.Result.Ok (), r3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit outer.shared.Failed.Insts.CoreConvertFromError residual
        ok (r4, r3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame outer.shared.Failed) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit outer.shared.Failed.Insts.CoreConvertFromError residual
    ok (r1, self)

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Transcript<'a>}::finish]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Transcript.finish
  (self : outer.shared.Transcript) :
  Result (core.result.Result Unit outer.shared.Failed)
  := do
  let r ← outer.rounds.Rounds.finish self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok ())
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit outer.shared.Failed.Insts.CoreConvertFromError residual

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Transcript<'a>}::first]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Transcript.first
  (self : outer.shared.Transcript) :
  Result ((core.result.Result outer.shared.First outer.shared.Failed) ×
    outer.shared.Transcript)
  := do
  let (r, r1) ← outer.rounds.Rounds.digest self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r2, r3) ← outer.opening.Points.draw r1
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (r4, r5) ← outer.opening.halves r3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r4
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        ok (core.result.Result.Ok (val, val1, val2), r5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r6 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            outer.shared.First outer.shared.Failed.Insts.CoreConvertFromError
            residual
        ok (r6, r5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          outer.shared.First outer.shared.Failed.Insts.CoreConvertFromError
          residual
      ok (r4, r3)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.shared.First outer.shared.Failed.Insts.CoreConvertFromError
        residual
    ok (r2, r1)

/-- [aggregate_verify::outer::shared::level_of]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.level_of
  (a : Array Std.Usize 4#usize) (i : Std.Usize) (columns : Std.Usize)
  (before : Std.Usize) :
  Result (core.result.Result outer.params.Level outer.shared.Failed)
  := do
  let k ← Array.index_usize a 0#usize
  let rate ← Array.index_usize a 1#usize
  let gq ← Array.index_usize a 2#usize
  let t ← Array.index_usize a 3#usize
  let b : Bool ←
    if 1#usize <= k
    then
      if k <= 8#usize
      then
        do
        let i1 ← k + 3#usize
        if i1 <= before
        then if 1#usize <= t
             then ok (t <= 256#usize)
             else ok false
        else ok false
      else ok false
    else ok false
  let r ← base.demand b outer.shared.Failed.Shape
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let n ← before - k
    let b1 : Bool ←
      if 1#usize <= rate
      then
        if rate <= 27#usize
        then do
             let i1 ← n + rate
             ok (i1 <= 27#usize)
        else ok false
      else ok false
    let r1 ← base.demand b1 outer.shared.Failed.Shape
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b2 : Bool ←
        if i > 0#usize
        then ok true
        else
          if 1#usize <= columns
          then do
               let i1 ← 1#usize <<< k
               ok (columns <= i1)
          else ok false
      let r2 ← base.demand b2 outer.shared.Failed.Shape
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let words ← if i = 0#usize
                    then ok columns
                    else 2#usize <<< k
        let i1 ← n + rate
        let i2 ← lift (UScalar.cast .U64 gq)
        let r3 ← outer.params.grinding i2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok { k, n, depth := i1, words, gq := val, t })
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            outer.params.Level outer.shared.Failed.Insts.CoreConvertFromError
            residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          outer.params.Level (core.convert.FromSame outer.shared.Failed)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        outer.params.Level (core.convert.FromSame outer.shared.Failed) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      outer.params.Level (core.convert.FromSame outer.shared.Failed) residual

/-- [aggregate_verify::outer::shared::levels_of]: loop body 0:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.shared.levels_of_loop.body
  (shapes : Slice (Array Std.Usize 4#usize)) (columns : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize)
  (levels : alloc.vec.Vec outer.params.Level) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec outer.params.Level)) (core.result.Result (alloc.vec.Vec
    outer.params.Level) outer.shared.Failed))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok levels))
  | some i =>
    let a ← Slice.index_usize shapes i
    let r ← outer.shared.level_of a i columns n
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let levels1 ← alloc.vec.Vec.push levels val
      ok (cont (iter1, val.n, levels1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec outer.params.Level) (core.convert.FromSame
          outer.shared.Failed) residual
      ok (done r1)

/-- [aggregate_verify::outer::shared::levels_of]: loop 0:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.shared.levels_of_loop
  (iter : core.ops.range.Range Std.Usize)
  (shapes : Slice (Array Std.Usize 4#usize)) (columns : Std.Usize)
  (n : Std.Usize) (levels : alloc.vec.Vec outer.params.Level) :
  Result (core.result.Result (alloc.vec.Vec outer.params.Level)
    outer.shared.Failed)
  := do
  loop
    (fun (iter1, n1, levels1) => outer.shared.levels_of_loop.body shapes
      columns iter1 n1 levels1)
    (iter, n, levels)

/-- [aggregate_verify::outer::shared::levels_of]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.levels_of
  (shapes : Slice (Array Std.Usize 4#usize)) (columns : Std.Usize)
  (n : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec outer.params.Level)
    outer.shared.Failed)
  := do
  let i := Slice.len shapes
  let b : Bool ←
    if 2#usize <= i
    then let i1 := Slice.len shapes
         ok (i1 <= 4#usize)
    else ok false
  let r ← base.demand b outer.shared.Failed.Shape
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 := Slice.len shapes
    outer.shared.levels_of_loop { start := 0#usize, «end» := i1 } shapes
      columns n (alloc.vec.Vec.new outer.params.Level)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec outer.params.Level) (core.convert.FromSame
      outer.shared.Failed) residual

/-- [aggregate_verify::outer::shared::elements]: loop body 0:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.shared.elements_loop.body
  (words : Slice (Array Std.U64 2#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec subfield.S2) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    subfield.S2)) (alloc.vec.Vec subfield.S2))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize words i
    let out1 ← alloc.vec.Vec.push out a
    ok (cont (iter1, out1))

/-- [aggregate_verify::outer::shared::elements]: loop 0:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.shared.elements_loop
  (iter : core.ops.range.Range Std.Usize)
  (words : Slice (Array Std.U64 2#usize)) (out : alloc.vec.Vec subfield.S2) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  loop
    (fun (iter1, out1) => outer.shared.elements_loop.body words iter1 out1)
    (iter, out)

/-- [aggregate_verify::outer::shared::elements]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.elements
  (words : Slice (Array Std.U64 2#usize)) :
  Result (alloc.vec.Vec subfield.S2)
  := do
  let i := Slice.len words
  let out := alloc.vec.Vec.with_capacity subfield.S2 i
  let i1 := Slice.len words
  outer.shared.elements_loop { start := 0#usize, «end» := i1 } words out

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Transcript<'a>}::open]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Transcript.open
  (self : outer.shared.Transcript)
  (p : ((Slice (Array Std.Usize 4#usize)) × Std.Usize))
  (first : outer.shared.First)
  (p1 : ((Slice (Array Std.U64 2#usize)) × (Slice (Array Std.U64 2#usize))))
  (value : Array Std.U64 2#usize) :
  Result ((core.result.Result Unit outer.shared.Failed) ×
    outer.shared.Transcript)
  := do
  let (shapes, columns) := p
  let (point, bit) := p1
  let (root, ahead, sent) := first
  let i := Slice.len point
  let r ← outer.shared.levels_of shapes columns i
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i1 := Slice.len bit
    let r1 ← base.demand (i1 = 6#usize) outer.shared.Failed.Shape
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r2, r3) ← outer.rounds.Rounds.list self 64#usize
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v ← outer.shared.elements bit
        let s := alloc.vec.Vec.deref v
        let v1 ← outer.embed.eq_table s
        let s1 := alloc.vec.Vec.deref v1
        let s2 := alloc.vec.Vec.deref val1
        let s3 ← outer.embed.dot s1 s2
        let b ← subfield.S2.Insts.CoreCmpPartialEqS2.eq s3 value
        let r4 ← base.check b base.Check.Slices
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r5, r6) ← outer.rounds.Rounds.pow r3 6#u32
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (v2, r7) ← outer.rounds.Rounds.chals r6 6#usize
            let s4 := alloc.vec.Vec.deref v2
            let delta ← outer.embed.eq_table s4
            let s5 := alloc.vec.Vec.deref val
            let s6 := alloc.vec.Vec.deref delta
            let s7 ← outer.steps.switch_claim s6 val1
            let (r8, r9) ← outer.opening.rounds r7 s5 root s7 (ahead, sent)
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r8
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let s8 := alloc.vec.Vec.deref delta
              let v3 ← outer.shared.elements point
              let s9 := alloc.vec.Vec.deref val2.point
              let s10 ← outer.steps.switch_weight s8 v3 s9
              let r10 ← outer.opening.Opened.close val2 s10
              let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r10
              match cf6 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (), r9)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r11 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit outer.shared.Failed.Insts.CoreConvertFromError
                    residual
                ok (r11, r9)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r10 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit outer.shared.Failed.Insts.CoreConvertFromError residual
              ok (r10, r9)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit outer.shared.Failed.Insts.CoreConvertFromError residual
            ok (r7, r6)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              Unit outer.shared.Failed.Insts.CoreConvertFromError residual
          ok (r5, r3)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r4 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit outer.shared.Failed.Insts.CoreConvertFromError residual
        ok (r4, r3)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame outer.shared.Failed) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame outer.shared.Failed) residual
    ok (r1, self)

/-- [aggregate_verify::outer::shared::width]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.width (grind : Std.U32) : Result Std.Usize := do
  let i ← outer.params.nonce_width grind
  ok (UScalar.cast .Usize i)

/-- [aggregate_verify::outer::shared::opening_nonce_bits]: loop body 0:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.outer.shared.opening_nonce_bits_loop.body
  (shapes : Slice (Array Std.Usize 4#usize))
  (iter : core.ops.range.Range Std.Usize) (n : Std.Usize) (bits : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    Std.Usize) (Std.Usize × Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (n, bits))
  | some i =>
    let shape ← Slice.index_usize shapes i
    let k ← Array.index_usize shape 0#usize
    let gq ← Array.index_usize shape 2#usize
    let i1 ← outer.params.pow_grind 4#u32
    let i2 ← outer.shared.width i1
    let i3 ← k * i2
    let i4 ← k - 1#usize
    let i5 ← outer.params.pow_grind 1#u32
    let i6 ← outer.shared.width i5
    let i7 ← i4 * i6
    let i8 ← i3 + i7
    let i9 ← lift (UScalar.cast .U32 gq)
    let i10 ← outer.shared.width i9
    let i11 ← i8 + i10
    let bits1 ← bits + i11
    let n1 ← n - k
    ok (cont (iter1, n1, bits1))

/-- [aggregate_verify::outer::shared::opening_nonce_bits]: loop 0:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
@[rust_loop]
def _root_.aggregate_verify.outer.shared.opening_nonce_bits_loop
  (iter : core.ops.range.Range Std.Usize)
  (shapes : Slice (Array Std.Usize 4#usize)) (n : Std.Usize) (bits : Std.Usize)
  :
  Result (Std.Usize × Std.Usize)
  := do
  loop
    (fun (iter1, n1, bits1) => outer.shared.opening_nonce_bits_loop.body shapes
      iter1 n1 bits1)
    (iter, n, bits)

/-- [aggregate_verify::outer::shared::opening_nonce_bits]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.opening_nonce_bits
  (shapes : Slice (Array Std.Usize 4#usize)) (n : Std.Usize) :
  Result Std.Usize
  := do
  let i ← outer.params.pow_grind 6#u32
  let bits ← outer.shared.width i
  let i1 := Slice.len shapes
  let (n1, bits1) ←
    outer.shared.opening_nonce_bits_loop { start := 0#usize, «end» := i1 }
      shapes n bits
  let i2 ← outer.params.pow_grind 2#u32
  let i3 ← outer.shared.width i2
  let i4 ← n1 * i3
  bits1 + i4

/-- [aggregate_verify::outer::shared::embed]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.embed
  (z : Array Std.U64 2#usize) : Result (Array Std.U64 4#usize) := do
  outer.embed.iota z

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Projection}::new]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Projection.new
  (rho : Array Std.U64 2#usize) : Result outer.shared.Projection := do
  let l ← outer.embed.Lam.new rho
  ok l

/-- [aggregate_verify::outer::shared::{aggregate_verify::outer::shared::Projection}::of]:
    Source: 'aggregate/verify/src/outer/shared.rs' -/
def _root_.aggregate_verify.outer.shared.Projection.of
  (self : outer.shared.Projection) (e : Array Std.U64 4#usize) :
  Result (Array Std.U64 2#usize)
  := do
  outer.embed.Lam.of self e

end aggregate_verify
