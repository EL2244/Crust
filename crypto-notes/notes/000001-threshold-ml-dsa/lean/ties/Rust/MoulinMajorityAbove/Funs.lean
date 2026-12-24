-- Written by code/translate.sh from the crate moulin-majority. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityAbove.Types
import Rust.MoulinCore.Models.Hash
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority

variable [X : moulin_majority.Ext]

/-- [moulin_majority::prepare::{moulin_majority::prepare::Prepare<P>}::at_commit]:
    Source: 'moulin/majority/src/prepare.rs' -/
def _root_.moulin_majority.prepare.Prepare.at_commit
  {P : Type} (ProgramInst : prepare.Program P) (self : prepare.Prepare P) :
  Result Bool
  := do
  match self.stage with
  | prepare.Stage.Early _ => ok false
  | prepare.Stage.Committed _ => ok true
  | prepare.Stage.Spread _ _ => ok false
  | prepare.Stage.Listed _ => ok false
  | prepare.Stage.Ended => ok false

/-- [moulin_majority::coordinator::{moulin_majority::coordinator::Preparing<P>}::committing]:
    Source: 'moulin/majority/src/coordinator.rs' -/
def _root_.moulin_majority.coordinator.Preparing.committing
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : coordinator.Preparing P) :
  Result Bool
  := do
  if self.ended
  then ok false
  else prepare.Prepare.at_commit prepareProgramInst self.follower

/-- [moulin_majority::key_file::HOLDS]
    Source: 'moulin/majority/src/key_file.rs' -/
@[global_simps, irreducible] def _root_.moulin_majority.key_file.HOLDS : Str := Rust.toStr "m/1/holds"

/-- [moulin_majority::key_file::report]:
    Source: 'moulin/majority/src/key_file.rs' -/
def _root_.moulin_majority.key_file.report
  (on : committee.Shared) (old : Slice Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  let m ← moulin_core.fips.PublicKey.impl.matrix on.key
  let rho ← moulin_core.fips.Matrix.impl.rho m
  let s ← moulin_core.fips.PublicKey.impl.t on.key
  let t ←
    moulin_core.pack.write_values
      moulin_core.field.Fq.Insts.Moulin_coreFieldScalar s
  let a ← committee.Committee.hash on.committee
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice on.name)
  let s3 ← lift (Array.to_slice rho)
  let s4 := alloc.vec.Vec.deref t
  let f ← committee.Committee.impl.form on.committee
  let s5 := alloc.vec.Vec.deref f.version
  let s6 ←
    lift (Array.to_slice (Array.make 6#usize [ s1, s2, s3, s4, s5, old ]))
  let s7 ← moulin_core.hash.encode s6
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) s7
  let s8 := alloc.vec.Vec.deref v
  alloc.slice.Slice.to_vec core.clone.CloneU8 s8

/-- [moulin_majority::key_file::message]:
    Source: 'moulin/majority/src/key_file.rs' -/
def _root_.moulin_majority.key_file.message
  (report : Slice Std.U8) : Result (alloc.vec.Vec Std.U8) := do
  let s ← lift (Array.to_slice (Array.make 1#usize [ 255#u8 ]))
  let out ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ report ]))
  let a ← moulin_core.hash.hash key_file.HOLDS s1
  let s2 ← lift (Array.to_slice a)
  alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s2

/-- [moulin_majority::key_file::spend]: loop body 0:
    Source: 'moulin/majority/src/key_file.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key_file.spend_loop0.body
  (batch : sign.Batch) (numbers : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) (free : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) (sign.Batch ×
    Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (batch, free))
  | some i =>
    let i1 ← Slice.index_usize numbers i
    let i2 ← lift (UScalar.cast .Usize i1)
    let i3 := alloc.vec.Vec.len batch.attempts
    let left : Bool ←
      if i2 < i3
      then
        do
        let i4 ← Slice.index_usize numbers i
        let i5 ← lift (UScalar.cast .Usize i4)
        let o1 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
            sign.Attempt)) batch.attempts i5
        ok (core.option.Option.is_some o1)
      else ok false
    if free
    then
      if i = 0#usize
      then ok (cont (iter1, left))
      else
        let i4 ← i - 1#usize
        let i5 ← Slice.index_usize numbers i4
        let i6 ← Slice.index_usize numbers i
        if i5 < i6
        then ok (cont (iter1, left))
        else ok (cont (iter1, false))
    else ok (cont (iter1, false))

/-- [moulin_majority::key_file::spend]: loop 0:
    Source: 'moulin/majority/src/key_file.rs' -/
@[rust_loop]
def _root_.moulin_majority.key_file.spend_loop0
  (iter : core.ops.range.Range Std.Usize) (batch : sign.Batch)
  (numbers : Slice Std.U8) (free : Bool) :
  Result (sign.Batch × Bool)
  := do
  loop
    (fun (iter1, free1) => key_file.spend_loop0.body batch numbers iter1 free1)
    (iter, free)

/-- [moulin_majority::key_file::spend]: loop body 1:
    Source: 'moulin/majority/src/key_file.rs' -/
@[rust_loop_body]
def _root_.moulin_majority.key_file.spend_loop1.body
  (numbers : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (batch : sign.Batch) (live : alloc.vec.Vec (Option sign.Attempt)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × sign.Batch ×
    (alloc.vec.Vec (Option sign.Attempt))) (sign.Batch × (alloc.vec.Vec (Option
    sign.Attempt))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (batch, live))
  | some i =>
    let i1 ← Slice.index_usize numbers i
    let i2 ← lift (UScalar.cast .Usize i1)
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        sign.Attempt)) batch.attempts i2
    let (o2, o3) := core.option.Option.take o1
    let live1 ← alloc.vec.Vec.push live o2
    let v := index_mut_back o3
    ok (cont (iter1, { batch with attempts := v }, live1))

/-- [moulin_majority::key_file::spend]: loop 1:
    Source: 'moulin/majority/src/key_file.rs' -/
@[rust_loop]
def _root_.moulin_majority.key_file.spend_loop1
  (iter : core.ops.range.Range Std.Usize) (batch : sign.Batch)
  (numbers : Slice Std.U8) (live : alloc.vec.Vec (Option sign.Attempt)) :
  Result (sign.Batch × (alloc.vec.Vec (Option sign.Attempt)))
  := do
  loop
    (fun (iter1, batch1, live1) => key_file.spend_loop1.body numbers iter1
      batch1 live1)
    (iter, batch, live)

/-- [moulin_majority::key_file::spend]:
    Source: 'moulin/majority/src/key_file.rs' -/
def _root_.moulin_majority.key_file.spend
  (batch : sign.Batch) (numbers : Slice Std.U8) (message : Slice Std.U8)
  (kind : Slice Std.U8) :
  Result ((core.result.Result sign.Spent Abort) × sign.Batch)
  := do
  let b ← sign.Batch.numbered batch
  let r ← require b Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b1 ← core.slice.Slice.is_empty numbers
    let i := Slice.len numbers
    let (batch1, free) ←
      key_file.spend_loop0 { start := 0#usize, «end» := i } batch numbers (¬
        b1)
    let r1 ← require free Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let i1 := Slice.len numbers
      let (batch2, live) ←
        key_file.spend_loop1 { start := 0#usize, «end» := i1 } batch1 numbers
          (alloc.vec.Vec.new (Option sign.Attempt))
      let v ← committee.counted numbers
      let s := alloc.vec.Vec.deref v
      let ch ← channel.Channel.branch batch2.ch s message kind
      let numbers1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 numbers
      let a ← moulin_core.fips.PublicKey.mu batch2.key message
      ok (core.result.Result.Ok { ch, numbers := numbers1, live, mu := a },
        batch2)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          sign.Spent (core.convert.FromSame Abort) residual
      ok (r2, batch1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        sign.Spent (core.convert.FromSame Abort) residual
    ok (r1, batch)

/-- [moulin_majority::sealed::chain::{moulin_majority::sealed::chain::Preparing<P>}::committing]:
    Source: 'moulin/majority/src/sealed/chain.rs' -/
def _root_.moulin_majority.sealed.chain.Preparing.committing
  {P : Type} (prepareProgramInst : prepare.Program P)
  (self : sealed.chain.Preparing P) :
  Result Bool
  := do
  if self.ended
  then ok false
  else coordinator.Preparing.committing prepareProgramInst self.inner

/-- [moulin_majority::sign::{moulin_majority::sign::Attempt}::handed]:
    Source: 'moulin/majority/src/sign.rs' -/
def _root_.moulin_majority.sign.Attempt.handed
  («public» : alloc.vec.Vec moulin_core.field.Fq)
  (statistic : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (coin : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (mask : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)) :
  Result sign.Attempt
  := do
  let i ← moulin_core.fips.LEN_K
  let v ←
    alloc.vec.from_elem moulin_core.field.Fq.Insts.CoreCloneClone
      moulin_core.field.Fq.ZERO i
  ok { image := v, «public», statistic, coin, mask }

end moulin_majority
