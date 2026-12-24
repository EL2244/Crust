-- Written by code/translate.sh from the crate aggregate-verify. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.Mldsa.Funs
import Rust.Registry.Funs
import Rust.AggregateVerify.Models.Ext
import Rust.AggregateVerify.Types.Lib
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace aggregate_verify

variable [X : Ext]

/-- [aggregate_verify::base::of_eights]: loop body 0:
    Source: 'aggregate/verify/src/lib.rs' -/
@[rust_loop_body]
def _root_.aggregate_verify.base.of_eights_loop.body
  (eights : Slice (Array Std.U8 8#usize))
  (iter : core.ops.range.Range Std.Usize) (out : alloc.vec.Vec Std.U64) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U64)) (alloc.vec.Vec Std.U64))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let a ← Slice.index_usize eights i
    let i1 ← lift (core.num.U64.from_le_bytes a)
    let out1 ← alloc.vec.Vec.push out i1
    ok (cont (iter1, out1))

/-- [aggregate_verify::base::of_eights]: loop 0:
    Source: 'aggregate/verify/src/lib.rs' -/
@[rust_loop]
def _root_.aggregate_verify.base.of_eights_loop
  (iter : core.ops.range.Range Std.Usize)
  (eights : Slice (Array Std.U8 8#usize)) (out : alloc.vec.Vec Std.U64) :
  Result (alloc.vec.Vec Std.U64)
  := do
  loop
    (fun (iter1, out1) => base.of_eights_loop.body eights iter1 out1)
    (iter, out)

/-- [aggregate_verify::base::of_eights]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.of_eights
  (eights : Slice (Array Std.U8 8#usize)) :
  Result (alloc.vec.Vec Std.U64)
  := do
  let i := Slice.len eights
  let out := alloc.vec.Vec.with_capacity Std.U64 i
  let i1 := Slice.len eights
  base.of_eights_loop { start := 0#usize, «end» := i1 } eights out

/-- [aggregate_verify::base::whole_words]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.whole_words (b : Slice Std.U8) : Result (alloc.vec.Vec Std.U64) := do
  let (s, _) ← core.slice.Slice.as_chunks 8#usize b
  base.of_eights s

/-- [aggregate_verify::base::demand]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.demand
  {T : Type} (ok1 : Bool) (refusal : T) :
  Result (core.result.Result Unit T)
  := do
  if ok1
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err refusal)

/-- [aggregate_verify::base::words]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.words
  (b : Slice Std.U8) :
  Result (core.result.Result (alloc.vec.Vec Std.U64) base.Error)
  := do
  let i := Slice.len b
  let b1 ← core.num.Usize.is_multiple_of i 8#usize
  if b1
  then let v ← base.whole_words b
       ok (core.result.Result.Ok v)
  else ok (core.result.Result.Err base.Error.Encoding)

/-- [aggregate_verify::base::check]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.check
  (ok1 : Bool) (what : base.Check) :
  Result (core.result.Result Unit base.Error)
  := do
  if ok1
  then ok (core.result.Result.Ok ())
  else ok (core.result.Result.Err (base.Error.Check what))

/-- [aggregate_verify::base::{aggregate_verify::base::Layout}::top]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.Layout.top (self : base.Layout) : Result Std.U64 := do
  let i ← 1#u64 <<< self.mu
  i - self.cut

/-- [aggregate_verify::base::{aggregate_verify::base::Layout}::m]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.Layout.m (self : base.Layout) : Result Std.Usize := do
  self.mi + 5#usize

/-- [aggregate_verify::base::{aggregate_verify::base::Layout}::size]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.Layout.size
  (x : Std.U64) : Result (core.result.Result Std.Usize base.Error) := do
  let i ← lift (UScalar.cast .Usize x)
  let i1 ← lift (UScalar.cast .U64 i)
  if i1 = x
  then let i2 ← lift (UScalar.cast .Usize x)
       ok (core.result.Result.Ok i2)
  else ok (core.result.Result.Err base.Error.Encoding)

/-- [aggregate_verify::base::{aggregate_verify::base::Layout}::MAX_MU]
    Source: 'aggregate/verify/src/lib.rs' -/
@[global_simps, irreducible] def _root_.aggregate_verify.base.Layout.MAX_MU : Std.U64 := 30#u64

/-- [aggregate_verify::base::{aggregate_verify::base::Layout}::from_words]:
    Source: 'aggregate/verify/src/lib.rs' -/
def _root_.aggregate_verify.base.Layout.from_words
  (w : Slice Std.U64) :
  Result (core.result.Result base.Layout base.Error)
  := do
  let i := Slice.len w
  if i < 8#usize
  then ok (core.result.Result.Err base.Error.Length)
  else
    let i1 ← Slice.index_usize w 0#usize
    let r ← base.check (i1 <= base.Layout.MAX_MU) base.Check.Layout
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i2 ← Slice.index_usize w 7#usize
      let i3 ← Slice.index_usize w 0#usize
      let i4 ← 1#u64 <<< i3
      let r1 ← base.check (i2 < i4) base.Check.Layout
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i5 ← Slice.index_usize w 0#usize
        let r2 ← base.Layout.size i5
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i6 ← Slice.index_usize w 1#usize
          let r3 ← base.Layout.size i6
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i7 ← Slice.index_usize w 2#usize
            let r4 ← base.Layout.size i7
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              let i8 ← Slice.index_usize w 3#usize
              let r5 ← base.Layout.size i8
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue val3 =>
                let i9 ← Slice.index_usize w 4#usize
                let r6 ← base.Layout.size i9
                let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
                match cf6 with
                | core.ops.control_flow.ControlFlow.Continue val4 =>
                  let i10 ← Slice.index_usize w 5#usize
                  let r7 ← base.Layout.size i10
                  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
                  match cf7 with
                  | core.ops.control_flow.ControlFlow.Continue val5 =>
                    let i11 ← Slice.index_usize w 6#usize
                    let r8 ← base.Layout.size i11
                    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
                    match cf8 with
                    | core.ops.control_flow.ControlFlow.Continue val6 =>
                      let i12 ← Slice.index_usize w 7#usize
                      ok (core.result.Result.Ok
                        {
                          mu := val,
                          lu := val1,
                          nn := val2,
                          nb := val3,
                          na := val4,
                          mi := val5,
                          sl := val6,
                          cut := i12
                        })
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        base.Layout (core.convert.FromSame base.Error) residual
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      base.Layout (core.convert.FromSame base.Error) residual
                | core.ops.control_flow.ControlFlow.Break residual =>
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    base.Layout (core.convert.FromSame base.Error) residual
              | core.ops.control_flow.ControlFlow.Break residual =>
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  base.Layout (core.convert.FromSame base.Error) residual
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                base.Layout (core.convert.FromSame base.Error) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              base.Layout (core.convert.FromSame base.Error) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            base.Layout (core.convert.FromSame base.Error) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          base.Layout (core.convert.FromSame base.Error) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        base.Layout (core.convert.FromSame base.Error) residual

end aggregate_verify
