-- Written by code/translate.sh from the crate moulin-helped. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinHelpedAbove.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_helped

variable [X : moulin_majority.Ext]

/-- Trait implementation: [core::array::equality::{impl core::cmp::PartialEq<[U; N]> for [T; N]}]
    Source: 'core/src/array/equality.rs' -/
@[reducible]
def _root_.moulin_helped.Array.Insts.CoreCmpPartialEqArray {T : Type} {U : Type} (N : Std.Usize)
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Array T N)
  (Array U N) := {
  eq := core.array.equality.PartialEqArray.eq cmpPartialEqInst
  ne := core.array.equality.PartialEqArray.ne cmpPartialEqInst
}

/-- Trait implementation: [core::slice::cmp::{impl core::cmp::PartialEq<[U]> for [T]}]
    Source: 'core/src/slice/cmp.rs' -/
@[reducible]
impl_def Slice.Insts.CoreCmpPartialEqSlice {T : Type} {U : Type}
  (cmpPartialEqInst : core.cmp.PartialEq T U) : core.cmp.PartialEq (Slice T)
  (Slice U) := {
  eq := core.slice.cmp.PartialEqSlice.eq cmpPartialEqInst
  ne := core.cmp.PartialEq.ne.trait_default (Slice.Insts.CoreCmpPartialEqSlice
    cmpPartialEqInst)
}

/-- Trait implementation: [zeroize::{impl zeroize::Zeroize for Z}]
    Source: 'zeroize/src/lib.rs' -/
@[reducible]
def _root_.moulin_helped.zeroize.Zeroize.Blanket {Z : Type} (DefaultIsZeroesInst :
  zeroize.DefaultIsZeroes Z) : zeroize.Zeroize Z := {
  zeroize := zeroize.Zeroize.Blanket.zeroize DefaultIsZeroesInst
}

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::serves]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.serves
  (self : deposit.Ready) (on : moulin_majority.committee.Shared) :
  Result Bool
  := do
  let a ← moulin_core.fips.PublicKey.impl.bytes on.key
  let a1 ← moulin_core.fips.PublicKey.impl.bytes self.batch.key
  let b ←
    core.cmp.impls.PartialEqShared.ne (Array.Insts.CoreCmpPartialEqArray
      1952#usize core.cmp.PartialEqU8) a a1
  if b
  then ok false
  else
    let s ← moulin_core.fips.PublicKey.impl.t on.key
    let s1 ← moulin_core.fips.PublicKey.impl.t self.batch.key
    let b1 ←
      core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
        moulin_core.field.Fq.Insts.CoreCmpPartialEqFq) s s1
    if b1
    then ok false
    else
      let i := alloc.vec.Vec.len self.batch.ch.group.old
      let i1 ← self.batch.ch.group.f + 1#usize
      if i = i1
      then ok true
      else
        let a2 ← moulin_majority.committee.Committee.hash on.committee
        let s2 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
        let (v, v1) := self.named
        let s3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
            Std.U8) v ()
        let b2 ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s2 s3
        if b2
        then
          let s4 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) on.name ()
          let s5 ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice
              Std.U8) v1 ()
          core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s4 s5
        else ok false

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::filed]: loop body 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.deposit.Ready.filed_loop.body
  (numbers : Slice Std.U8) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option deposit.Guard))
  (guards : alloc.vec.Vec (Option deposit.Guard)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option deposit.Guard)) × (alloc.vec.Vec (Option deposit.Guard)))
    ((alloc.vec.Vec (Option deposit.Guard)) × (alloc.vec.Vec (Option
    deposit.Guard))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, guards))
  | some i =>
    let i1 ← Slice.index_usize numbers i
    let i2 ← lift (UScalar.cast .Usize i1)
    let (o1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        deposit.Guard)) v i2
    let (o2, o3) := core.option.Option.take o1
    let guards1 ← alloc.vec.Vec.push guards o2
    let v1 := index_mut_back o3
    ok (cont (iter1, v1, guards1))

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::filed]: loop 0:
    Source: 'moulin/helped/src/deposit.rs' -/
@[rust_loop]
def _root_.moulin_helped.deposit.Ready.filed_loop
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Option deposit.Guard)) (numbers : Slice Std.U8)
  (guards : alloc.vec.Vec (Option deposit.Guard)) :
  Result ((alloc.vec.Vec (Option deposit.Guard)) × (alloc.vec.Vec (Option
    deposit.Guard)))
  := do
  loop
    (fun (iter1, v1, guards1) => deposit.Ready.filed_loop.body numbers iter1 v1
      guards1)
    (iter, v, guards)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::filed]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.filed
  (self : deposit.Ready) (numbers : Slice Std.U8)
  (on : moulin_majority.committee.Shared) (old : Slice Std.U8) :
  Result ((core.result.Result (short.Short × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← alloc.vec.Vec.is_empty Global self.guards
  let b1 ← if b
           then ok false
           else deposit.Ready.serves self on
  let r ← moulin_majority.require b1 moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let v ← moulin_majority.key_file.report on old
    let s := alloc.vec.Vec.deref v
    let message ← moulin_majority.key_file.message s
    let s1 := alloc.vec.Vec.deref message
    let s2 ← lift (Array.to_slice (Array.make 1#usize [ deposit.SHORT ]))
    let (r1, b2) ← moulin_majority.key_file.spend self.batch numbers s1 s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := Slice.len numbers
      let (v1, guards) ←
        deposit.Ready.filed_loop { start := 0#usize, «end» := i } self.guards
          numbers (alloc.vec.Vec.new (Option deposit.Guard))
      let s3 := alloc.vec.Vec.deref message
      let p ←
        short.Short.start { self with batch := b2, guards := v1 } val guards s3
      ok (core.result.Result.Ok p, { self with batch := b2, guards := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
      ok (r2, { self with batch := b2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::sign_key_file]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.sign_key_file
  (self : deposit.Ready) (numbers : Slice Std.U8)
  (on : moulin_majority.committee.Shared) (old : Slice Std.U8) :
  Result ((core.result.Result (short.Short × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let i := alloc.vec.Vec.len self.batch.ch.group.old
  let i1 ← self.batch.ch.group.f + 1#usize
  let b : Bool ←
    if i = i1
    then ok true
    else
      do
      let b1 ← moulin_majority.channel.Channel.is_party self.batch.ch
      ok (¬ b1)
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    deposit.Ready.filed self numbers on old
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (short.Short × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, self)

/-- [moulin_helped::deposit::{moulin_helped::deposit::Ready}::file_request]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.Ready.file_request
  (self : deposit.Ready) (numbers : Slice Std.U8)
  (on : moulin_majority.committee.Shared) (old : Slice Std.U8) (kind : Std.U8)
  :
  Result (alloc.vec.Vec Std.U8)
  := do
  let v ← moulin_majority.key_file.report on old
  let s := alloc.vec.Vec.deref v
  let v1 ← moulin_majority.key_file.message s
  let s1 := alloc.vec.Vec.deref v1
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ kind ]))
  moulin_majority.sign.Batch.request self.batch numbers s1 s2

/-- [moulin_helped::coordinator::{moulin_helped::coordinator::FourRounds}::key_file]:
    Source: 'moulin/helped/src/coordinator.rs' -/
def _root_.moulin_helped.coordinator.FourRounds.key_file
  (ready : deposit.Ready) (set : Slice Std.U8) (numbers : Slice Std.U8)
  (on : moulin_majority.committee.Shared) (old : Slice Std.U8) :
  Result ((core.result.Result (coordinator.FourRounds × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort) × deposit.Ready)
  := do
  let b ← deposit.Ready.led ready set
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, ready1) ← deposit.Ready.sign_key_file ready numbers on old
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (follower, _) := val
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 set
      let v1 ← deposit.Ready.file_request ready1 numbers on old deposit.SHORT
      ok (core.result.Result.Ok ({ follower, set := v, ended := false }, v1),
        ready1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (coordinator.FourRounds × (alloc.vec.Vec Std.U8))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, ready1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (coordinator.FourRounds × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, ready)

/-- [moulin_helped::deposit::term_counts]:
    Source: 'moulin/helped/src/deposit.rs' -/
def _root_.moulin_helped.deposit.term_counts
  (attempts : Std.Usize) (signers : Std.Usize) :
  Result (Array Std.Usize 2#usize)
  := do
  let i ← deposit.TERM
  let i1 ← i * attempts
  let i2 ← deposit.GRAM
  let i3 ← i2 + i1
  let i4 ← 8#usize * signers
  let i5 ← 8#usize + i4
  let i6 ← i5 * attempts
  ok (Array.make 2#usize [ i3, i6 ])

/-- [moulin_helped::sealed::{moulin_helped::sealed::Prepare}::start]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Prepare.start
  (share : moulin_majority.committee.Share) (task : Slice Std.U8)
  (source : moulin_majority.sealed.Source) :
  Result (core.result.Result (sealed.Prepare × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let b ← committee.whole share
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← moulin_majority.sealed.inner_task task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o ← committee.read_batch val share.public
      match o with
      | none => ok (core.result.Result.Err moulin_majority.Abort.Task)
      | some task1 =>
        let r2 ←
          moulin_majority.sealed.party.Prepare.start_on
            moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
            share task1 source
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (inner, message) := val1
          ok (core.result.Result.Ok (inner, message))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (sealed.Prepare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            moulin_majority.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sealed.Prepare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sealed.Prepare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::Prepare}::unsealed]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Prepare.unsealed
  (share : moulin_majority.committee.Share) (task : Slice Std.U8)
  (seed : Array Std.U8 64#usize) :
  Result (core.result.Result (sealed.Prepare × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let b ← committee.whole share
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← committee.read_batch task share.public
    match o with
    | none => ok (core.result.Result.Err moulin_majority.Abort.Task)
    | some task1 =>
      let r1 ←
        moulin_majority.prepare.Prepare.start_on
          moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
          share task1 seed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (inner, message) := val
        let p ←
          moulin_majority.sealed.party.Prepare.unsealed
            moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
            inner
        ok (core.result.Result.Ok (p, message))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (sealed.Prepare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sealed.Prepare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::Prepare}::round]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Prepare.round
  (self : sealed.Prepare) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step (Option deposit.Ready))
    moulin_majority.Abort) × sealed.Prepare)
  := do
  let (r, p) ←
    moulin_majority.sealed.party.Prepare.round
      moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram self
      incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    match val with
    | moulin_majority.Step.Send message =>
      ok (core.result.Result.Ok (moulin_majority.Step.Send message), p)
    | moulin_majority.Step.Done o message =>
      match o with
      | none =>
        ok (core.result.Result.Ok (moulin_majority.Step.Done none message), p)
      | some batch =>
        let e ←
          moulin_majority.sealed.party.Prepare.early
            moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
            p
        let v ← committee.signers e.task
        let s := alloc.vec.Vec.deref v
        let (ready, term) ← deposit.Ready.deposit batch s
        let e1 ←
          moulin_majority.sealed.party.Prepare.early
            moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
            p
        let p1 ← committee.named e1.task
        let (last, p2) ←
          moulin_majority.sealed.party.Prepare.last
            moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
            p ready.batch.ch term
        ok (core.result.Result.Ok (moulin_majority.Step.Done (some
          { ready with named := p1 }) last), p2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.Step (Option deposit.Ready)) (core.convert.FromSame
        moulin_majority.Abort) residual
    ok (r1, p)

/-- [moulin_helped::sealed::{moulin_helped::sealed::Prepare}::handed]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Prepare.handed
  (self : sealed.Prepare) (tags1 : Slice Std.U8) :
  Result moulin_majority.Abort
  := do
  moulin_majority.sealed.party.Prepare.handed
    moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram self
    tags1

/-- [moulin_helped::sealed::{moulin_helped::sealed::Prepare}::disclose]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Prepare.disclose
  (self : sealed.Prepare) : Result (Option (alloc.vec.Vec Std.U8)) := do
  moulin_majority.sealed.party.Prepare.disclose
    moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram self

/-- [moulin_helped::sealed::{moulin_helped::sealed::Desk}::start]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Desk.start
  (on : moulin_majority.committee.Shared)
  (task : moulin_majority.committee.Task)
  (strings : Array (Array Std.U8 64#usize) 2#usize) (sealed1 : Bool) :
  Result (Option (sealed.Desk × (alloc.vec.Vec Std.U8)))
  := do
  let v ← moulin_majority.committee.Task.write task
  let s := alloc.vec.Vec.deref v
  let o ← committee.read_batch s on
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let t ← moulin_majority.committee.Task.Insts.CoreCloneClone.clone val
    let (rounds, bytes) ←
      moulin_majority.sealed.chain.Preparing.start
        moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram on t
        strings sealed1
    ok (some
      ({
         rounds,
         task := val,
         hand := (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
       }, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (sealed.Desk × (alloc.vec.Vec Std.U8)) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::Desk}::group]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Desk.group
  (self : sealed.Desk) : Result moulin_majority.group.Group := do
  moulin_majority.sealed.chain.Preparing.group
    moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
    self.rounds

/-- [moulin_helped::sealed::{moulin_helped::sealed::Desk}::round]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Desk.round
  (self : sealed.Desk) (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (moulin_majority.coordinator.Turn
    moulin_majority.sign.Batch) moulin_majority.sealed.chain.Stop) ×
    sealed.Desk)
  := do
  let (turn, p) ←
    moulin_majority.sealed.chain.Preparing.round
      moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
      self.rounds messages
  match turn with
  | core.result.Result.Ok _ => ok (turn, { self with rounds := p })
  | core.result.Result.Err s =>
    match s with
    | moulin_majority.sealed.chain.Stop.Failed _ =>
      ok (turn, { self with rounds := p })
    | moulin_majority.sealed.chain.Stop.Hand hand =>
      let v ←
        alloc.vec.CloneVec.clone (core.clone.CloneallocvecVec
          core.clone.CloneU8) hand
      ok (turn, { self with rounds := p, hand := v })

/-- [moulin_helped::sealed::{moulin_helped::sealed::Desk}::handed]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Desk.handed
  (self : sealed.Desk) (answers : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result moulin_majority.select.Findings
  := do
  let g ←
    moulin_majority.sealed.chain.Preparing.group
      moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
      self.rounds
  let s := alloc.vec.Vec.deref self.task.group.old
  let s1 := alloc.vec.Vec.deref self.hand
  moulin_majority.sealed.chain.handed g s s1 answers

/-- [moulin_helped::sealed::{moulin_helped::sealed::Desk}::identify]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Desk.identify
  (self : sealed.Desk) (disclosures : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result moulin_majority.select.Findings
  := do
  moulin_majority.sealed.chain.Preparing.identify
    moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
    self.rounds disclosures

/-- [moulin_helped::sealed::{moulin_helped::sealed::Desk}::collect]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Desk.collect
  (self : sealed.Desk) (batch : moulin_majority.sign.Batch)
  (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result (core.result.Result deposit.Ready moulin_majority.coordinator.Failure)
  := do
  let c ←
    moulin_majority.sealed.chain.Preparing.channel
      moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
      self.rounds
  let b ←
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 batch.ch.session
      c.session
  if b
  then
    ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Abort
      moulin_majority.Abort.Task))
  else
    let r ←
      moulin_majority.sealed.chain.Preparing.open_last
        moulin_majority.prepare.Either.Insts.Moulin_majorityPrepareProgram
        self.rounds messages
    match r with
    | core.result.Result.Ok opened =>
      let s := alloc.vec.Vec.deref opened
      coordinator.collect batch self.task s
    | core.result.Result.Err found =>
      ok (core.result.Result.Err (moulin_majority.coordinator.Failure.Found
        found))

/-- [moulin_helped::sealed::{moulin_helped::sealed::KeyGen}::start]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.KeyGen.start
  (committee1 : moulin_majority.committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (source : moulin_majority.sealed.Source) :
  Result (core.result.Result (sealed.KeyGen × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let b ← committee.ours committee1
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      moulin_majority.sealed.party.Layer.keygen committee1 kem_seed task source
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (inner, layer, message) := val
      let kg ← keygen.KeyGen.on inner
      ok (core.result.Result.Ok ({ inner := kg, layer }, message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sealed.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sealed.KeyGen × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::KeyGen}::unsealed]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.KeyGen.unsealed
  (inner : keygen.KeyGen) (seed : Array Std.U8 64#usize) :
  Result sealed.KeyGen
  := do
  let l ← moulin_majority.sealed.party.Layer.off seed
  ok { inner, layer := l }

/-- [moulin_helped::sealed::{moulin_helped::sealed::KeyGen}::round]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.KeyGen.round
  (self : sealed.KeyGen) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step
    moulin_majority.committee.Share) moulin_majority.Abort) × sealed.KeyGen)
  := do
  let (r, l, c) ←
    moulin_majority.sealed.party.Layer.take self.layer self.inner.inner.ch
      incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let inner ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
        { «end» := val }
    let c1 ←
      keygen.KeyGen.channel
        { self.inner with inner := { self.inner.inner with ch := c } }
    let (seed, l1) ← moulin_majority.sealed.party.Layer.wide_seed l c1 inner
    let a ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) seed
    let (r1, kg) ←
      keygen.KeyGen.round
        { self.inner with inner := { self.inner.inner with ch := c } } inner a
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | moulin_majority.Step.Send message =>
        let c2 ← keygen.KeyGen.channel kg
        let (v, l2) ←
          moulin_majority.sealed.party.Layer.send l1 c2 false message
        ok (core.result.Result.Ok (moulin_majority.Step.Send v),
          { inner := kg, layer := l2 })
      | moulin_majority.Step.Done share message =>
        let c2 ← keygen.KeyGen.channel kg
        let (v, l2) ←
          moulin_majority.sealed.party.Layer.send l1 c2 false message
        ok (core.result.Result.Ok (moulin_majority.Step.Done share v),
          { inner := kg, layer := l2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.Step moulin_majority.committee.Share)
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r2, { inner := kg, layer := l1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.Step moulin_majority.committee.Share)
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1,
      {
        inner := { self.inner with inner := { self.inner.inner with ch := c } },
        layer := l
      })

/-- [moulin_helped::sealed::{moulin_helped::sealed::KeyGen}::confirm]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.KeyGen.confirm
  (self : sealed.KeyGen) (incoming : Slice Std.U8) :
  Result (core.result.Result Unit moulin_majority.Abort)
  := do
  let (r, _, c) ←
    moulin_majority.sealed.party.Layer.take self.layer self.inner.inner.ch
      incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
        { «end» := val }
    keygen.KeyGen.confirm
      { self.inner with inner := { self.inner.inner with ch := c } } s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame moulin_majority.Abort) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::task]: loop body 1:
    Source: 'moulin/helped/src/sealed.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.sealed.Reshare.task_loop0_loop0.body
  (c : moulin_majority.committee.Committee)
  («to» : moulin_majority.committee.Committee) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some j =>
    if apart
    then
      let i1 ← lift (UScalar.cast .U8 i)
      let s ← moulin_majority.committee.Committee.key «to» i1
      let i2 ← lift (UScalar.cast .U8 j)
      let s1 ← moulin_majority.committee.Committee.key c i2
      let apart1 ←
        core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice
          core.cmp.PartialEqU8) s s1
      ok (cont (iter1, apart1))
    else ok (cont (iter1, false))

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::task]: loop 1:
    Source: 'moulin/helped/src/sealed.rs' -/
@[rust_loop]
def _root_.moulin_helped.sealed.Reshare.task_loop0_loop0
  (iter : core.ops.range.Range Std.Usize)
  (c : moulin_majority.committee.Committee)
  («to» : moulin_majority.committee.Committee) (apart : Bool) (i : Std.Usize) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => sealed.Reshare.task_loop0_loop0.body c «to» i iter1
      apart1)
    (iter, apart)

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::task]: loop body 0:
    Source: 'moulin/helped/src/sealed.rs' -/
@[rust_loop_body]
def _root_.moulin_helped.sealed.Reshare.task_loop0.body
  (c : moulin_majority.committee.Committee)
  («to» : moulin_majority.committee.Committee)
  (iter : core.ops.range.Range Std.Usize) (apart : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done apart)
  | some i =>
    let i1 ← moulin_majority.committee.Committee.n c
    let i2 ← i1 + 1#usize
    let apart1 ←
      sealed.Reshare.task_loop0_loop0 { start := 1#usize, «end» := i2 } c «to»
        apart i
    ok (cont (iter1, apart1))

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::task]: loop 0:
    Source: 'moulin/helped/src/sealed.rs' -/
@[rust_loop]
def _root_.moulin_helped.sealed.Reshare.task_loop0
  (iter : core.ops.range.Range Std.Usize)
  (c : moulin_majority.committee.Committee)
  («to» : moulin_majority.committee.Committee) (apart : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, apart1) => sealed.Reshare.task_loop0.body c «to» iter1 apart1)
    (iter, apart)

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::task]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Reshare.task
  (bytes : Slice Std.U8) («from» : moulin_majority.committee.Shared)
  («to» : moulin_majority.committee.Committee) :
  Result (core.result.Result moulin_majority.committee.Task
    moulin_majority.Abort)
  := do
  let b ← committee.ours «from».committee
  let apart ← if b
              then committee.ours «to»
              else ok false
  let i ← moulin_majority.committee.Committee.n «to»
  let i1 ← i + 1#usize
  let apart1 ←
    sealed.Reshare.task_loop0 { start := 1#usize, «end» := i1 }
      «from».committee «to» apart
  let r ← moulin_majority.require apart1 moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← moulin_majority.sealed.inner_task bytes
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o ← moulin_majority.committee.Task.read_reshare val «from» «to»
      match o with
      | none => ok (core.result.Result.Err moulin_majority.Abort.Task)
      | some task =>
        let t ← moulin_majority.sealed.sealed_task task
        ok (core.result.Result.Ok t)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_majority.committee.Task (core.convert.FromSame
        moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_majority.committee.Task (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::give]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Reshare.give
  (share : moulin_majority.committee.Share)
  («to» : moulin_majority.committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (source : moulin_majority.sealed.Source) :
  Result (core.result.Result (sealed.Reshare × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let b ← committee.whole share
  let r ← moulin_majority.require b moulin_majority.Abort.Task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ← sealed.Reshare.task task share.public «to»
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let keys ← moulin_majority.prepare.placed share val.group
      let v ← moulin_majority.ext.kem_key kem_seed
      let s := alloc.vec.Vec.deref v
      let drawn ←
        moulin_majority.sealed.Source.draw source val.group.kind false s
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) drawn
      let s1 := alloc.vec.Vec.deref v1
      let r2 ←
        moulin_majority.pairs.Greeting.sealed val share.public.committee «to»
          false kem_seed keys s1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (c, _, _) := val1
        let i ← moulin_majority.group.Group.point val.group c.me
        let r3 ←
          moulin_majority.require (i = share.index) moulin_majority.Abort.Task
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (inner, message) ← reshare.Reshare.new val share.public «to» val1
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) share.mod_p
          let s2 := alloc.vec.Vec.deref v2
          let v3 ←
            alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone
              s2
          let s3 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v3
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) share.mod_q
          let s4 := alloc.vec.Vec.deref v4
          let v5 ←
            alloc.slice.Slice.to_vec moulin_core.field.Fq.Insts.CoreCloneClone
              s4
          let s5 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fq.Insts.ZeroizeDefaultIsZeroes) v5
          let l ← moulin_majority.sealed.party.Layer.new true
          ok (core.result.Result.Ok
            ({
               inner := { inner with held := (s3, s5) },
               layer := l,
               idle := false
             }, message))
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (sealed.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            moulin_majority.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (sealed.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          moulin_majority.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sealed.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sealed.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::take]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Reshare.take
  («from» : moulin_majority.committee.Shared)
  («to» : moulin_majority.committee.Committee)
  (kem_seed : Array Std.U8 64#usize) (task : Slice Std.U8)
  (source : moulin_majority.sealed.Source) :
  Result (core.result.Result (sealed.Reshare × (alloc.vec.Vec Std.U8))
    moulin_majority.Abort)
  := do
  let r ← sealed.Reshare.task task «from» «to»
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← moulin_majority.ext.kem_key kem_seed
    let s := alloc.vec.Vec.deref v
    let drawn ← moulin_majority.sealed.Source.draw source val.group.kind true s
    let s1 ← moulin_majority.channel.empty
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) drawn
    let s2 := alloc.vec.Vec.deref v1
    let r1 ←
      moulin_majority.pairs.Greeting.sealed val «from».committee «to» true
        kem_seed s1 s2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (inner, message) ← reshare.Reshare.new val «from» «to» val1
      let l ← moulin_majority.sealed.party.Layer.new true
      ok (core.result.Result.Ok ({ inner, layer := l, idle := false },
        message))
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (sealed.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        moulin_majority.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (sealed.Reshare × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      moulin_majority.Abort) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::unsealed]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Reshare.unsealed
  (inner : reshare.Reshare) : Result sealed.Reshare := do
  let l ← moulin_majority.sealed.party.Layer.new false
  ok { inner, layer := l, idle := false }

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::step]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Reshare.step
  (self : sealed.Reshare) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step (Option
    moulin_majority.committee.Share)) moulin_majority.Abort) × sealed.Reshare)
  := do
  if self.idle
  then
    let (r, l, c) ←
      moulin_majority.sealed.party.Layer.idle self.layer self.inner.ch
        (self.inner.ch.round = 5#usize) incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      if self.inner.ch.round = 5#usize
      then
        ok (core.result.Result.Ok (moulin_majority.Step.Done none val),
          {
            inner := { self.inner with ch := c },
            layer := l,
            idle := (¬ (self.inner.ch.round = 5#usize))
          })
      else
        ok (core.result.Result.Ok (moulin_majority.Step.Send val),
          {
            inner := { self.inner with ch := c },
            layer := l,
            idle := (¬ (self.inner.ch.round = 5#usize))
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.Step (Option moulin_majority.committee.Share))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1,
        { inner := { self.inner with ch := c }, layer := l, idle := true })
  else
    let (r, l, c) ←
      moulin_majority.sealed.party.Layer.take self.layer self.inner.ch incoming
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
          { «end» := val }
      let (r1, r2) ← reshare.Reshare.round { self.inner with ch := c } s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | moulin_majority.Step.Send message =>
          let (v, l1) ←
            moulin_majority.sealed.party.Layer.send l r2.ch false message
          ok (core.result.Result.Ok (moulin_majority.Step.Send v),
            { inner := r2, layer := l1, idle := false })
        | moulin_majority.Step.Done share message =>
          let (message1, l1) ←
            moulin_majority.sealed.party.Layer.send l r2.ch false message
          let b := core.option.Option.is_none share
          let b1 : Bool ←
            if b
            then moulin_majority.sealed.party.Layer.is_on l1
            else ok false
          if b1
          then
            ok (core.result.Result.Ok (moulin_majority.Step.Send message1),
              { inner := r2, layer := l1, idle := true })
          else
            ok (core.result.Result.Ok (moulin_majority.Step.Done share
              message1), { inner := r2, layer := l1, idle := false })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.Step (Option moulin_majority.committee.Share))
            (core.convert.FromSame moulin_majority.Abort) residual
        ok (r3, { inner := r2, layer := l, idle := false })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (moulin_majority.Step (Option moulin_majority.committee.Share))
          (core.convert.FromSame moulin_majority.Abort) residual
      ok (r1,
        { inner := { self.inner with ch := c }, layer := l, idle := false })

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::round]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Reshare.round
  (self : sealed.Reshare) (incoming : Slice Std.U8) :
  Result ((core.result.Result (moulin_majority.Step (Option
    moulin_majority.committee.Share)) moulin_majority.Abort) × sealed.Reshare)
  := do
  let (step, self1) ← sealed.Reshare.step self incoming
  if self1.inner.ch.round = 6#usize
  then
    let r ← reshare.Reshare.forget self1.inner
    ok (step, { self1 with inner := r })
  else ok (step, self1)

/-- [moulin_helped::sealed::{moulin_helped::sealed::Reshare}::confirm]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Reshare.confirm
  (self : sealed.Reshare) (incoming : Slice Std.U8) :
  Result (core.result.Result Unit moulin_majority.Abort)
  := do
  let (r, _, c) ←
    moulin_majority.sealed.party.Layer.take self.layer self.inner.ch incoming
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) incoming
        { «end» := val }
    reshare.Reshare.confirm { self.inner with ch := c } s
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Unit (core.convert.FromSame moulin_majority.Abort) residual

/-- [moulin_helped::sealed::{moulin_helped::sealed::Keying}::keygen]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Keying.keygen
  (committee1 : moulin_majority.committee.Committee) (sealed1 : Bool) :
  Result (Option (sealed.Keying × (alloc.vec.Vec Std.U8)))
  := do
  let b ← committee.ours committee1
  if b
  then
    let (follower, bytes) ←
      moulin_majority.sealed.chain.follow_keygen committee1 sealed1
    let kg ← keygen.KeyGen.on follower
    let inner ← coordinator.Keying.on (coordinator.Follower.KeyGen kg)
    let c ← moulin_majority.sealed.chain.Chain.new sealed1
    ok (some ({ inner, chain := c, ended := false }, bytes))
  else ok none

/-- [moulin_helped::sealed::{moulin_helped::sealed::Keying}::reshare]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Keying.reshare
  («from» : moulin_majority.committee.Shared) (set : Slice Std.U8)
  («to» : moulin_majority.committee.Committee) (sealed1 : Bool) :
  Result (Option (sealed.Keying × (alloc.vec.Vec Std.U8)))
  := do
  let b ← committee.ours «from».committee
  if b
  then
    let b1 ← committee.ours «to»
    if b1
    then
      let o ← moulin_majority.committee.Task.reshare «from» set «to»
      let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let task ←
          if sealed1
          then moulin_majority.sealed.sealed_task val
          else ok val
        let r ← reshare.Reshare.follow task «from» «to»
        let inner ← coordinator.Keying.on (coordinator.Follower.Reshare r)
        let c ← moulin_majority.sealed.chain.Chain.new sealed1
        let v ← moulin_majority.committee.Task.write task
        ok (some ({ inner, chain := c, ended := false }, v))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (sealed.Keying × (alloc.vec.Vec Std.U8)) residual
    else ok none
  else ok none

/-- [moulin_helped::sealed::{moulin_helped::sealed::Keying}::round]:
    Source: 'moulin/helped/src/sealed.rs' -/
def _root_.moulin_helped.sealed.Keying.round
  (self : sealed.Keying) (messages : Slice (Option (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (moulin_majority.coordinator.Turn
    moulin_majority.committee.Shared) moulin_majority.Abort) × sealed.Keying)
  := do
  let r ←
    moulin_majority.require (¬ self.ended) moulin_majority.Abort.OutOfTurn
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let opened ←
      moulin_majority.sealed.chain.Opened.Insts.CoreDefaultDefault.default
    let b ← moulin_majority.sealed.chain.Chain.encrypts self.chain
    if b
    then
      let c ← coordinator.Keying.channel self.inner
      let r1 ←
        moulin_majority.sealed.chain.Chain.open_keying self.chain c.group
          messages
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s := alloc.vec.Vec.deref val.messages
        let (r2, k) ← coordinator.Keying.round self.inner s
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let c1 ← coordinator.Keying.channel k
          match val1 with
          | moulin_majority.coordinator.Turn.Reply reply =>
            let (r3, c2) ←
              moulin_majority.sealed.chain.Chain.wrap self.chain c1.session val
                reply
            ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
              r3), { inner := k, chain := c2, ended := false })
          | moulin_majority.coordinator.Turn.Done shared reply =>
            let b1 ← moulin_majority.sealed.chain.Chain.is_on self.chain
            let (c2, shared1) ←
              if b1
              then ok (self.chain, { shared with «name» := self.chain.view })
              else ok (self.chain, shared)
            let (r3, c3) ←
              moulin_majority.sealed.chain.Chain.wrap c2 c1.session val reply
            ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Done
              shared1 r3), { inner := k, chain := c3, ended := true })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (moulin_majority.coordinator.Turn
              moulin_majority.committee.Shared) (core.convert.FromSame
              moulin_majority.Abort) residual
          ok (r3, { self with inner := k, ended := true })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.coordinator.Turn moulin_majority.committee.Shared)
            (core.convert.FromSame moulin_majority.Abort) residual
        ok (r2, { self with ended := true })
    else
      let (r1, k) ← coordinator.Keying.round self.inner messages
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let c ← coordinator.Keying.channel k
        match val with
        | moulin_majority.coordinator.Turn.Reply reply =>
          let (r2, c1) ←
            moulin_majority.sealed.chain.Chain.wrap self.chain c.session opened
              reply
          ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Reply
            r2), { inner := k, chain := c1, ended := false })
        | moulin_majority.coordinator.Turn.Done shared reply =>
          let b1 ← moulin_majority.sealed.chain.Chain.is_on self.chain
          let (c1, shared1) ←
            if b1
            then ok (self.chain, { shared with «name» := self.chain.view })
            else ok (self.chain, shared)
          let (r2, c2) ←
            moulin_majority.sealed.chain.Chain.wrap c1 c.session opened reply
          ok (core.result.Result.Ok (moulin_majority.coordinator.Turn.Done
            shared1 r2), { inner := k, chain := c2, ended := true })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (moulin_majority.coordinator.Turn moulin_majority.committee.Shared)
            (core.convert.FromSame moulin_majority.Abort) residual
        ok (r2, { self with inner := k, ended := true })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (moulin_majority.coordinator.Turn moulin_majority.committee.Shared)
        (core.convert.FromSame moulin_majority.Abort) residual
    ok (r1, self)

end moulin_helped
