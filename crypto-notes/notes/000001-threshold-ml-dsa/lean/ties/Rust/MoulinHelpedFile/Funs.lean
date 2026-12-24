-- Written by code/translate.sh from the crate moulin-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinHelpedFile.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_helped

variable [X : moulin_majority.Ext]

/-- [moulin_helped::long_file::{moulin_helped::deposit::Ready}::filed_long]: loop body 0:
    Source: 'moulin/helped/src/long_file.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.long_file.Ready.filed_long_loop.body
  (numbers : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option deposit.Guard)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option deposit.Guard))) (alloc.vec.Vec (Option deposit.Guard)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some i =>
    let i1 ← Slice.index_usize numbers i
    let i2 ← lift (UScalar.cast .Usize i1)
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        deposit.Guard)) v i2
    let v1 := index_mut_back none
    ok (cont (iter1, v1))

/-- [moulin_helped::long_file::{moulin_helped::deposit::Ready}::filed_long]: loop 0:
    Source: 'moulin/helped/src/long_file.rs' -/
@[rust_loop]
def _root_.moulin_helped.long_file.Ready.filed_long_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option deposit.Guard)) (numbers : Slice Std.U8) :
  Result (alloc.vec.Vec (Option deposit.Guard))
  := do
  loop
    (fun (iter1, v1) => long_file.Ready.filed_long_loop.body numbers iter1 v1)
    (iter, v)

/-- [moulin_helped::long_file::{moulin_helped::deposit::Ready}::filed_long]:
    Source: 'moulin/helped/src/long_file.rs' -/
def _root_.moulin_helped.long_file.Ready.filed_long
  (self : deposit.Ready) (numbers : Slice Std.U8)
  (on : moulin_majority.committee.Shared) (old : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.sign.Signing × (alloc.vec.Vec
    Std.U8)) moulin_majority.Abort) × deposit.Ready)
  := do
  let i := alloc.vec.Vec.len self.batch.ch.group.old
  let i1 ← 2#usize * self.batch.ch.group.f
  let r ← moulin_majority.require (i > i1) moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let b ← deposit.Ready.serves self on
    let r1 ← moulin_majority.require b moulin_majority.Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let v ← moulin_majority.key_file.report on old
      let s := alloc.vec.Vec.deref v
      let message ← moulin_majority.key_file.message s
      let s1 := alloc.vec.Vec.deref message
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ deposit.LONG ]))
      let (r2, b1) ← moulin_majority.key_file.spend self.batch numbers s1 s2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let b2 ← alloc.vec.Vec.is_empty Global self.guards
        let i2 ← if b2
                 then ok 0#usize
                 else ok (Slice.len numbers)
        let v1 ←
          long_file.Ready.filed_long_loop { start := 0#usize, «end» := i2 }
            self.guards numbers
        let p ← moulin_majority.sign.Signing.start val
        ok (core.result.Result.Ok p, { self with batch := b1, guards := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.sign.Signing × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame moulin_majority.Abort) residual
        ok (r3, { self with batch := b1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.sign.Signing × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.sign.Signing × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::coordinator::long_key_file]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.long_key_file
  (ready : deposit.Ready) (set : Slice Std.U8) (numbers : Slice Std.U8)
  (on : moulin_majority.committee.Shared) (old : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.coordinator.Online ×
    (alloc.vec.Vec Std.U8)) moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← deposit.Ready.led ready set
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, ready1) ← long_file.Ready.filed_long ready numbers on old
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (follower, _) := val
      let o ← moulin_majority.coordinator.Online.on follower set
      let v ← deposit.Ready.file_request ready1 numbers on old deposit.LONG
      ok (core.result.Result.Ok (o, v), ready1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.coordinator.Online × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, ready1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.coordinator.Online × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, ready)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::asked]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.asked
  (self : deposit.Ready) (request : Slice Std.U8)
  (on : moulin_majority.committee.Shared) (old : Slice Std.U8) (kind : Std.U8)
  :
  Result (core.result.Result (alloc.vec.Vec Std.U8) moulin_majority.Abort)
  := do
  let o ← moulin_core.hash.spans request 4#usize
  match o with
  | none => ok (core.result.Result.Err moulin_majority.Abort.Task)
  | some parts =>
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.hash.Span) parts 1#usize
    let counted ← moulin_core.hash.Span.of s request
    let b ← core.slice.Slice.is_empty counted
    let r ← moulin_majority.require (¬ b) moulin_majority.Abort.Task
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) counted
          { start := 1#usize }
      let v ← deposit.Ready.file_request self s1 on old kind
      let b1 ←
        alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Slice.eq Global
          core.cmp.PartialEqU8 v request
      let r1 ← moulin_majority.require b1 moulin_majority.Abort.Task
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) counted
            { start := 1#usize }
        let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        ok (core.result.Result.Ok v1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_majority.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame moulin_majority.Abort)
        residual

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::sign_own_file]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.sign_own_file
  (self : deposit.Ready) (request : Slice Std.U8)
  (share : moulin_majority.committee.Share) (old : Slice Std.U8) :
  Result ((core.result.Result (short.Short × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← committee.whole share
  let (ch, share1, b1) ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref self.batch.ch.group.old
      let b2 ←
        moulin_majority.committee.Committee.admits share.public.committee s
      ok (self.batch.ch, share, b2)
    else ok (self.batch.ch, share, false)
  let r ← moulin_majority.require b1 moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← moulin_majority.prepare.placed share1 ch.group
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) ch.pair_keys
    let s2 := alloc.vec.Vec.deref v1
    let b2 ← moulin_majority.channel.same s1 s2
    let r1 ← moulin_majority.require b2 moulin_majority.Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ←
        deposit.Ready.asked { self with batch := { self.batch with ch } }
          request share1.public old deposit.SHORT
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s3 := alloc.vec.Vec.deref val
        deposit.Ready.filed { self with batch := { self.batch with ch } } s3
          share1.public old
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            moulin_majority.Abort) residual
        ok (r3, { self with batch := { self.batch with ch } })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r2, { self with batch := { self.batch with ch } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, { self with batch := { self.batch with ch } })

/-- [moulin_helped::long_file::{moulin_helped::deposit::Ready}::own_long]:
    Source: 'moulin/helped/src/long_file.rs' -/
def _root_.moulin_helped.long_file.Ready.own_long
  (self : deposit.Ready) (request : Slice Std.U8)
  (share : moulin_majority.committee.Share) (old : Slice Std.U8) :
  Result ((core.result.Result (deposit.Long × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← committee.whole share
  let (ch, share1, b1) ←
    if b
    then
      do
      let s := alloc.vec.Vec.deref self.batch.ch.group.old
      let b2 ←
        moulin_majority.committee.Committee.admits share.public.committee s
      ok (self.batch.ch, share, b2)
    else ok (self.batch.ch, share, false)
  let r ← moulin_majority.require b1 moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← moulin_majority.prepare.placed share1 ch.group
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) s
    let s1 := alloc.vec.Vec.deref v
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) ch.pair_keys
    let s2 := alloc.vec.Vec.deref v1
    let b2 ← moulin_majority.channel.same s1 s2
    let r1 ← moulin_majority.require b2 moulin_majority.Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ←
        deposit.Ready.asked { self with batch := { self.batch with ch } }
          request share1.public old deposit.LONG
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s3 := alloc.vec.Vec.deref val
        let (r3, self1) ←
          long_file.Ready.filed_long
            { self with batch := { self.batch with ch } } s3 share1.public old
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (signing, first) := val1
          ok (core.result.Result.Ok (signing, first), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              moulin_majority.Abort) residual
          ok (r4, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            moulin_majority.Abort) residual
        ok (r3, { self with batch := { self.batch with ch } })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r2, { self with batch := { self.batch with ch } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, { self with batch := { self.batch with ch } })

/-- [moulin_helped::long_file::{moulin_helped::deposit::Ready}::sign_own_file_long]:
    Source: 'moulin/helped/src/long_file.rs' -/
def _root_.moulin_helped.long_file.Ready.sign_own_file_long
  (self : deposit.Ready) (request : Slice Std.U8)
  (share : moulin_majority.committee.Share) (old : Slice Std.U8) :
  Result ((core.result.Result (deposit.Long × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let s := alloc.vec.Vec.deref self.signers
  let b ← moulin_majority.channel.Channel.among self.batch.ch s
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    long_file.Ready.own_long self request share old
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::long_file::{moulin_helped::deposit::Ready}::help_own_file_long]:
    Source: 'moulin/helped/src/long_file.rs' -/
def _root_.moulin_helped.long_file.Ready.help_own_file_long
  (self : deposit.Ready) (request : Slice Std.U8)
  (share : moulin_majority.committee.Share) (old : Slice Std.U8) :
  Result ((core.result.Result (deposit.Long × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let s := alloc.vec.Vec.deref self.signers
  let b ← moulin_majority.channel.Channel.among self.batch.ch s
  let r ← moulin_majority.require (¬ b) moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    long_file.Ready.own_long self request share old
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (deposit.Long × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

end moulin_helped
