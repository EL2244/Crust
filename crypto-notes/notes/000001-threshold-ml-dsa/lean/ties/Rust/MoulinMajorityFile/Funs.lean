-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFile.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : moulin_majority.Ext]

/-- [moulin_majority::key_file::start]:
    Source: 'moulin/majority/src/key_file.rs' -/
def _root_.moulin_majority.key_file.start
  (batch : sign.Batch) (numbers : Slice Std.U8) (message : Slice Std.U8) :
  Result ((core.result.Result (sign.Signing × (alloc.vec.Vec Std.U8)) Abort) ×
    sign.Batch)
  := do
  let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
  let (r, batch1) ← key_file.spend batch numbers message s
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let p ← sign.Signing.start val
    ok (core.result.Result.Ok p, batch1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sign.Signing × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, batch1)

/-- [moulin_majority::key_file::sign]:
    Source: 'moulin/majority/src/key_file.rs' -/
def _root_.moulin_majority.key_file.sign
  (batch : sign.Batch) (share : committee.Share) (old : Slice Std.U8)
  (request : Slice Std.U8) :
  Result ((core.result.Result (sign.Signing × (alloc.vec.Vec Std.U8)) Abort) ×
    sign.Batch)
  := do
  let b ← committee.Committee.is_own share.public.committee
  let (batch1, b1) ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref batch.ch.group.old
      let b2 ← committee.Committee.admits share.public.committee s
      ok (batch, b2)
    else ok (batch, false)
  let r ← require b1 Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ← key_file.report share.public old
    let s := alloc.vec.Vec.deref v
    let message ← key_file.message s
    let own ← prepare.placed share batch1.ch.group
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) own
    let s1 := alloc.vec.Vec.deref v1
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) batch1.ch.pair_keys
    let s2 := alloc.vec.Vec.deref v2
    let b2 ← channel.same s1 s2
    let r1 ← require b2 Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let o ← moulin_core.hash.spans request 3#usize
      match o with
      | none => ok (core.result.Result.Err Abort.Task, batch1)
      | some parts =>
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.hash.Span) parts 1#usize
        let numbers ← moulin_core.hash.Span.of s3 request
        let b3 ← core.slice.Slice.is_empty numbers
        let b4 : Bool ←
          if b3
          then ok false
          else
            do
            let s4 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) numbers
                { start := 1#usize }
            let s5 := alloc.vec.Vec.deref message
            let s6 ← lift (Array.to_slice (Std.Array.empty Std.U8))
            let v3 ← sign.Batch.request batch1 s4 s5 s6
            alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
              core.cmp.PartialEqU8 v3 request
        let r2 ← require b4 Abort.Task
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) numbers
              { start := 1#usize }
          let s5 := alloc.vec.Vec.deref message
          key_file.start batch1 s4 s5
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (sign.Signing × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              Abort) residual
          ok (r3, batch1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (sign.Signing × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
          residual
      ok (r2, batch1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sign.Signing × (alloc.vec.Vec Std.U8)) (core.convert.FromSame Abort)
        residual
    ok (r1, batch1)

end moulin_majority
