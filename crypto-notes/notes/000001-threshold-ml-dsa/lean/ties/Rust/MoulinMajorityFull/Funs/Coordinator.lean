-- Written by code/translate.sh from the crate moulin-majority-full. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinMajorityFull.Funs.AllocSrcAlloc
import Rust.MoulinMajorityFull.Funs.AllocSrcSync
import Rust.MoulinMajorityFull.Funs.Batch
import Rust.MoulinMajorityFull.Funs.CoordinatorRelay
import Rust.MoulinMajorityFull.Funs.CoordinatorRound
import Rust.MoulinMajorityFull.Funs.Hash
import Rust.MoulinMajorityFull.Funs.KeyShare
import Rust.MoulinMajorityFull.Funs.PackedCommit
import Rust.MoulinMajorityFull.Funs.PackedShape
import Rust.MoulinMajorityFull.Funs.Quorum
import Rust.MoulinMajorityFull.Funs.Replay
import Rust.MoulinMajorityFull.Funs.Resharing
import Rust.MoulinMajorityFull.Funs.Secret
import Rust.MoulinMajorityFull.Funs.Signing
import Rust.MoulinMajorityFull.Funs.Task
import Rust.MoulinMajorityFull.Funs.Wire
import Rust.MoulinMajorityFull.Funs.ZeroizeSrcLib
import Rust.MoulinMajorityFull.Models.Channel
import Rust.MoulinMajorityFull.Models.Course
import Rust.MoulinMajorityFull.Models.CourseTypes
import Rust.MoulinMajorityFull.Models.Hash
import Rust.MoulinMajorityFull.Models.Types
import Rust.MoulinMajorityFull.Types.Coordinator
import Rust.MoulinMajorityFull.Types.CoordinatorInbound
import Rust.MoulinMajorityFull.Types.CoordinatorRelay
import Rust.MoulinMajorityFull.Types.KeyShare
import Rust.MoulinMajorityFull.Types.Lib
import Rust.MoulinMajorityFull.Types.Link
import Rust.MoulinMajorityFull.Types.LinkLine
import Rust.MoulinMajorityFull.Types.Plan
import Rust.MoulinMajorityFull.Types.Quorum
import Rust.MoulinMajorityFull.Types.Replay
import Rust.MoulinMajorityFull.Types.Task
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_majority_full

variable [X : MoulinMajority.Rust.Ext]

/-- Trait implementation: [moulin_majority_full::coordinator::{impl core::marker::StructuralPartialEq for moulin_majority_full::coordinator::Turn}]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[reducible]
def _root_.moulin_majority_full.coordinator.Turn.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq coordinator.Turn := {
}

/-- [moulin_majority_full::coordinator::{impl core::cmp::PartialEq<moulin_majority_full::coordinator::Turn> for moulin_majority_full::coordinator::Turn}::eq]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Turn.Insts.CoreCmpPartialEqTurn.eq
  (self : coordinator.Turn) (other : coordinator.Turn) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  if self1 = other1
  then
    match self with
    | coordinator.Turn.Round => ok true
    | coordinator.Turn.Stored => ok true
    | coordinator.Turn.Ready => ok true
    | coordinator.Turn.Signed __self_0 =>
      match other with
      | coordinator.Turn.Round => ok true
      | coordinator.Turn.Stored => ok true
      | coordinator.Turn.Ready => ok true
      | coordinator.Turn.Signed __arg1_0 =>
        alloc.vec.partial_eq.PartialEqVec.eq (core.cmp.PartialEqVec
          core.cmp.PartialEqU8) __self_0 __arg1_0
  else ok false

/-- Trait implementation: [moulin_majority_full::coordinator::{impl core::cmp::PartialEq<moulin_majority_full::coordinator::Turn> for moulin_majority_full::coordinator::Turn}]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[reducible]
impl_def coordinator.Turn.Insts.CoreCmpPartialEqTurn : core.cmp.PartialEq
  coordinator.Turn coordinator.Turn := {
  eq := coordinator.Turn.Insts.CoreCmpPartialEqTurn.eq
  ne := core.cmp.PartialEq.ne.trait_default
    coordinator.Turn.Insts.CoreCmpPartialEqTurn
}

/-- [moulin_majority_full::coordinator::{impl core::cmp::Eq for moulin_majority_full::coordinator::Turn}::assert_fields_are_eq]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Turn.Insts.CoreCmpEq.assert_fields_are_eq
  (self : coordinator.Turn) : Result Unit := do
  ok ()

/-- Trait implementation: [moulin_majority_full::coordinator::{impl core::cmp::Eq for moulin_majority_full::coordinator::Turn}]
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[reducible]
def _root_.moulin_majority_full.coordinator.Turn.Insts.CoreCmpEq : core.cmp.Eq coordinator.Turn := {
  partialEqInst := coordinator.Turn.Insts.CoreCmpPartialEqTurn
  assert_fields_are_eq := coordinator.Turn.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::new]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.new
  (quorum1 : alloc.sync.Arc quorum.Quorum) (steps : coordinator.channel.Course)
  (log : Option replay.Log) (failed : coordinator.channel.Flag) :
  Result coordinator.Coordinator
  := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone quorum1
  let f ← coordinator.nothing
  ok
    {
      quorum := quorum1,
      whole := a,
      steps := (some steps),
      round := none,
      done := none,
      ready := none,
      «name» := none,
      last := false,
      opened := 0#usize,
      readers := { start := 0#usize, «end» := 0#usize },
      log,
      inquiry := none,
      found := f,
      noted := (alloc.vec.Vec.new Std.Usize),
      failed
    }

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::of]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.of
  (quorum1 : alloc.sync.Arc quorum.Quorum) (job : coordinator.Job)
  (log : Option replay.Log) :
  Result coordinator.Coordinator
  := do
  let a ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone quorum1
  let a1 := Array.repeat 64#usize 0#u8
  let a2 := Array.repeat 2#usize a1
  let steps ← coordinator.channel.Course.new a a2 job
  let f ← coordinator.channel.Flag.new
  coordinator.Coordinator.new quorum1 steps log f

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::key_generation]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Coordinator.key_generation_loop.body
  (iter : core.ops.range.Range Std.Usize) (parties : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parties)
  | some place =>
    let i ← lift (UScalar.cast .U8 place)
    let i1 ← i + 1#u8
    let parties1 ← alloc.vec.Vec.push parties i1
    ok (cont (iter1, parties1))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::key_generation]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Coordinator.key_generation_loop
  (iter : core.ops.range.Range Std.Usize) (parties : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, parties1) => coordinator.Coordinator.key_generation_loop.body
      iter1 parties1)
    (iter, parties)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::key_generation]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.key_generation
  (committee : Slice Std.U8) :
  Result (Option (coordinator.Coordinator × (alloc.vec.Vec Std.U8)))
  := do
  let o ← key_share.Committee.read committee
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← key_share.Committee.n val
    let parties ←
      coordinator.Coordinator.key_generation_loop
        { start := 0#usize, «end» := i } (alloc.vec.Vec.new Std.U8)
    let hash1 ← key_share.Committee.hash val
    let i1 := alloc.vec.Vec.len parties
    let w ← lift (UScalar.cast .U8 i1)
    let q ←
      quorum.Quorum.of
        {
          kind := task.Kind.KeyGeneration,
          attempts := 0#u8,
          committee := hash1,
          parties,
          key_share := none,
          new := none,
          key := none,
          k := 1#u8,
          w
        } val none
    let quorum1 ← alloc.sync.Arc.new q
    let bytes ←
      task.Task.write
        {
          kind := task.Kind.KeyGeneration,
          attempts := 0#u8,
          committee := hash1,
          parties,
          key_share := none,
          new := none,
          key := none,
          k := 1#u8,
          w
        }
    let c ←
      coordinator.Coordinator.of quorum1 (coordinator.Job.Key
        {
          kind := task.Kind.KeyGeneration,
          attempts := 0#u8,
          committee := hash1,
          parties,
          key_share := none,
          new := none,
          key := none,
          k := 1#u8,
          w
        } val) none
    ok (some (c, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (coordinator.Coordinator × (alloc.vec.Vec Std.U8)) residual

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::batch_of]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Coordinator.batch_of_loop0.body
  (k : Std.U8) (w : Std.U8) (committee : key_share.Committee)
  (hash1 : Array Std.U8 64#usize) («name» : Array Std.U8 64#usize)
  (kind : task.Kind) (parties : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) (attempts : Std.U8) :
  Result (ControlFlow Std.U8 Std.U8)
  := do
  if attempts > 4#u8
  then
    let b ←
      batch.carried
        {
          kind,
          attempts,
          committee := hash1,
          parties,
          key_share := (some «name»),
          new := none,
          key := (some a),
          k,
          w
        } committee
    if b
    then ok (done attempts)
    else let i ← attempts - 4#u8
         ok (cont i)
  else ok (done attempts)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::batch_of]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Coordinator.batch_of_loop0
  (k : Std.U8) (w : Std.U8) (committee : key_share.Committee)
  (hash1 : Array Std.U8 64#usize) («name» : Array Std.U8 64#usize)
  (kind : task.Kind) (attempts : Std.U8) (parties : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) :
  Result Std.U8
  := do
  loop
    (fun attempts1 => coordinator.Coordinator.batch_of_loop0.body k w committee
      hash1 «name» kind parties a attempts1)
    attempts

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::batch_of]: loop body 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Coordinator.batch_of_loop1.body
  (k : Std.U8) (w : Std.U8) (committee : key_share.Committee)
  (hash1 : Array Std.U8 64#usize) («name» : Array Std.U8 64#usize)
  (kind : task.Kind) (parties : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) (attempts : Std.U8) :
  Result (ControlFlow Std.U8 Std.U8)
  := do
  if attempts > 4#u8
  then
    let b ←
      batch.carried
        {
          kind,
          attempts,
          committee := hash1,
          parties,
          key_share := (some «name»),
          new := none,
          key := (some a),
          k,
          w
        } committee
    if b
    then ok (done attempts)
    else let i ← attempts - 4#u8
         ok (cont i)
  else ok (done attempts)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::batch_of]: loop 1:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Coordinator.batch_of_loop1
  (k : Std.U8) (w : Std.U8) (committee : key_share.Committee)
  (hash1 : Array Std.U8 64#usize) («name» : Array Std.U8 64#usize)
  (kind : task.Kind) (attempts : Std.U8) (parties : alloc.vec.Vec Std.U8)
  (a : Array Std.U8 64#usize) :
  Result Std.U8
  := do
  loop
    (fun attempts1 => coordinator.Coordinator.batch_of_loop1.body k w committee
      hash1 «name» kind parties a attempts1)
    attempts

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::batch_of]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.batch_of
  (report : Slice Std.U8) (committee : Slice Std.U8) (parties : Slice Std.U8)
  (attempts : Std.U8) (a : Array Std.U8 2#usize)
  (fresh : Array (Array Std.U8 64#usize) 2#usize) :
  Result (Option (coordinator.Coordinator × (alloc.vec.Vec Std.U8)))
  := do
  let k ← Array.index_usize a 0#usize
  let w ← Array.index_usize a 1#usize
  let o ← key_share.Committee.read committee
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let i ← lift (UScalar.cast .Usize attempts)
    let b ← task.batch_attempts i
    if b
    then
      let o1 ← key_share.Report.on val report
      let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let kind ← if k > 1#u8
                   then ok task.Kind.Packed
                   else ok task.Kind.Batch
        let least ← quorum.least_set val
        let i1 := Slice.len parties
        let i2 ← key_share.Committee.f val
        let i3 ← lift (UScalar.cast .Usize k)
        let i4 ← lift (UScalar.cast .Usize w)
        let fits ← packed.shape.packs i1 i2 least i3 i4
        let b1 ← task.Kind.Insts.CoreCmpPartialEqKind.eq kind task.Kind.Packed
        if b1
        then
          if fits
          then
            let parties1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 parties
            let a1 ← key_share.key_hash val1.key
            let i5 ←
              coordinator.Coordinator.batch_of_loop0 k w val val1.committee
                val1.name kind attempts parties1 a1
            let q ←
              quorum.Quorum.of
                {
                  kind,
                  attempts := i5,
                  committee := val1.committee,
                  parties := parties1,
                  key_share := (some val1.name),
                  new := none,
                  key := (some a1),
                  k,
                  w
                } val none
            let quorum1 ← alloc.sync.Arc.new q
            let bytes ←
              task.Task.write
                {
                  kind,
                  attempts := i5,
                  committee := val1.committee,
                  parties := parties1,
                  key_share := (some val1.name),
                  new := none,
                  key := (some a1),
                  k,
                  w
                }
            let t ←
              task.Task.Insts.CoreCloneClone.clone
                {
                  kind,
                  attempts := i5,
                  committee := val1.committee,
                  parties := parties1,
                  key_share := (some val1.name),
                  new := none,
                  key := (some a1),
                  k,
                  w
                }
            let a2 ←
              alloc.sync.Arc.Insts.CoreCloneClone.clone
                alloc.alloc.Global.Insts.CoreAllocAllocatorClone quorum1
            let i6 ← key_share.Committee.params val
            let log ← replay.Log.new t a2 i6
            let c ←
              coordinator.Coordinator.of quorum1 (coordinator.Job.Batch
                {
                  kind,
                  attempts := i5,
                  committee := val1.committee,
                  parties := parties1,
                  key_share := (some val1.name),
                  new := none,
                  key := (some a1),
                  k,
                  w
                } val val1.key fresh) (some log)
            ok (some (c, bytes))
          else ok none
        else
          let parties1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 parties
          let a1 ← key_share.key_hash val1.key
          let i5 ←
            coordinator.Coordinator.batch_of_loop1 k w val val1.committee
              val1.name kind attempts parties1 a1
          let q ←
            quorum.Quorum.of
              {
                kind,
                attempts := i5,
                committee := val1.committee,
                parties := parties1,
                key_share := (some val1.name),
                new := none,
                key := (some a1),
                k,
                w
              } val none
          let quorum1 ← alloc.sync.Arc.new q
          let bytes ←
            task.Task.write
              {
                kind,
                attempts := i5,
                committee := val1.committee,
                parties := parties1,
                key_share := (some val1.name),
                new := none,
                key := (some a1),
                k,
                w
              }
          let t ←
            task.Task.Insts.CoreCloneClone.clone
              {
                kind,
                attempts := i5,
                committee := val1.committee,
                parties := parties1,
                key_share := (some val1.name),
                new := none,
                key := (some a1),
                k,
                w
              }
          let a2 ←
            alloc.sync.Arc.Insts.CoreCloneClone.clone
              alloc.alloc.Global.Insts.CoreAllocAllocatorClone quorum1
          let i6 ← key_share.Committee.params val
          let log ← replay.Log.new t a2 i6
          let c ←
            coordinator.Coordinator.of quorum1 (coordinator.Job.Batch
              {
                kind,
                attempts := i5,
                committee := val1.committee,
                parties := parties1,
                key_share := (some val1.name),
                new := none,
                key := (some a1),
                k,
                w
              } val val1.key fresh) (some log)
          ok (some (c, bytes))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (coordinator.Coordinator × (alloc.vec.Vec Std.U8)) residual
    else ok none
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (coordinator.Coordinator × (alloc.vec.Vec Std.U8)) residual

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::batch]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.batch
  (report : Slice Std.U8) (committee : Slice Std.U8) (parties : Slice Std.U8)
  (attempts : Std.U8) (fresh : Array (Array Std.U8 64#usize) 2#usize) :
  Result (Option (coordinator.Coordinator × (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len parties
  let i1 ← lift (UScalar.cast .U8 i)
  coordinator.Coordinator.batch_of report committee parties attempts
    (Array.make 2#usize [ 1#u8, i1 ]) fresh

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::packed]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.packed
  (report : Slice Std.U8) (committee : Slice Std.U8) (parties : Slice Std.U8)
  (attempts : Std.U8) (a : Array Std.U8 2#usize)
  (fresh : Array (Array Std.U8 64#usize) 2#usize) :
  Result (Option (coordinator.Coordinator × (alloc.vec.Vec Std.U8)))
  := do
  let k ← Array.index_usize a 0#usize
  let w ← Array.index_usize a 1#usize
  if k < 2#u8
  then ok none
  else
    coordinator.Coordinator.batch_of report committee parties attempts
      (Array.make 2#usize [ k, w ]) fresh

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::resharing]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.resharing
  (report : Slice Std.U8) (committee : Slice Std.U8) (parties : Slice Std.U8)
  (new : Slice Std.U8) :
  Result (Option (coordinator.Coordinator × (alloc.vec.Vec Std.U8)))
  := do
  let o ← key_share.Committee.read committee
  let cf ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o1 ← key_share.Committee.read new
    let cf1 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o2 ← key_share.Report.on val report
      let cf2 ← core.option.Option.Insts.CoreOpsTry_traitTry.branch o2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let a ← key_share.Committee.hash val
        let task1 ← resharing.task a parties val2.name val2.key val1
        let q ← quorum.Quorum.of task1 val (some val1)
        let quorum1 ← alloc.sync.Arc.new q
        let bytes ← task.Task.write task1
        let c ←
          coordinator.Coordinator.of quorum1 (coordinator.Job.Resharing task1)
            none
        ok (some (c, bytes))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
          (coordinator.Coordinator × (alloc.vec.Vec Std.U8)) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
        (coordinator.Coordinator × (alloc.vec.Vec Std.U8)) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual
      (coordinator.Coordinator × (alloc.vec.Vec Std.U8)) residual

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::attempts]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.attempts
  (self : coordinator.Coordinator) : Result (alloc.vec.Vec Std.U8) := do
  match self.ready with
  | none => ok (alloc.vec.Vec.new Std.U8)
  | some ready => signing.Attempts.left ready.attempts

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::signing]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.signing
  (self : coordinator.Coordinator) (attempts : Slice Std.U8)
  (message : Slice Std.U8) :
  Result ((core.result.Result (coordinator.Coordinator × (alloc.vec.Vec
    Std.U8)) End) × coordinator.Coordinator)
  := do
  let b ← coordinator.channel.Flag.raised self.failed
  if b
  then ok (core.result.Result.Err End.NoRun, self)
  else
    match self.ready with
    | none => ok (core.result.Result.Err End.NoRun, self)
    | some ready =>
      let attempts1 ← task.counted attempts
      let s := alloc.vec.Vec.deref attempts1
      let (r, a) ← signing.Attempts.take ready.attempts true s message
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) ready.digest ()
        let s2 := alloc.vec.Vec.deref attempts1
        let s3 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, message ]))
        let a1 ← hash.hash (Rust.toStr "sign") s3
        let s4 ←
          core.array.Array.index (core.ops.index.IndexSlice
            (core.slice.index.SliceIndexRangeFullSlice Std.U8)) ready.rid ()
        let s5 := alloc.vec.Vec.deref attempts1
        let s6 ← lift (Array.to_slice (Array.make 3#usize [ s4, s5, message ]))
        let s7 ← hash.encode s6
        let v ←
          secret.Secret.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe
            U8.Insts.ZeroizeDefaultIsZeroes) s7
        let s8 := alloc.vec.Vec.deref v
        let opening ← alloc.slice.Slice.to_vec core.clone.CloneU8 s8
        let a2 ←
          alloc.sync.Arc.Insts.CoreCloneClone.clone
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.quorum
        let steps ←
          coordinator.channel.Course.new a2
            (Array.make 2#usize [ ready.rid, a1 ]) (coordinator.Job.Signing
            val)
        let a3 ←
          alloc.sync.Arc.Insts.CoreCloneClone.clone
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.quorum
        let f ← coordinator.channel.Flag.share self.failed
        let online ← coordinator.Coordinator.new a3 steps none f
        let a4 ←
          alloc.sync.Arc.Insts.CoreCloneClone.clone
            alloc.alloc.Global.Insts.CoreAllocAllocatorClone self.whole
        ok (core.result.Result.Ok ({ online with whole := a4 }, opening),
          { self with ready := (some { ready with attempts := a }) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (coordinator.Coordinator × (alloc.vec.Vec Std.U8))
            (core.convert.FromSame End) residual
        ok (r1, { self with ready := (some { ready with attempts := a }) })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::schedule]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.schedule
  (self : coordinator.Coordinator) (outbound : coordinator.Outbound) :
  Result coordinator.Coordinator
  := do
  let a ←
    if outbound.kept
    then
      do
      let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
      let b ← task.Kind.Insts.CoreCmpPartialEqKind.eq q.kind task.Kind.Packed
      if b
      then
        let q1 ←
          alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
        let q2 ← packed.commit.kept q1
        alloc.sync.Arc.new q2
      else ok self.quorum
    else ok self.quorum
  let o ← if outbound.logged
          then ok self.log
          else ok none
  let o1 ←
    match o with
    | none => ok none
    | some log =>
      do
      let s := alloc.vec.Vec.deref outbound.fields
      let log1 ← replay.Log.open log s
      ok (some log1)
  let a1 ←
    alloc.sync.Arc.Insts.CoreCloneClone.clone
      alloc.alloc.Global.Insts.CoreAllocAllocatorClone a
  let r ← coordinator.Round.new outbound.fields outbound.data a1
  let i ← self.opened + 1#usize
  ok
    {
      self
        with
        quorum := a,
        round := (some r),
        last := outbound.last,
        opened := i,
        log := o1
    }

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::run_on]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.run_on
  (self : coordinator.Coordinator) (inbound : Option coordinator.Inbound) :
  Result ((core.result.Result Unit End) × coordinator.Coordinator)
  := do
  let (o, o1) := core.option.Option.take self.steps
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (stand, val1) ← coordinator.channel.Course.run val inbound
    let (f, val2) ← coordinator.channel.Course.left val1
    let f1 ← coordinator.join self.found f
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch stand
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val3 =>
      match val3 with
      | link.line.Stand.Waiting outbound =>
        let self1 ←
          coordinator.Coordinator.schedule
            { self with steps := (some val2), found := f1 } outbound
        ok (core.result.Result.Ok (), self1)
      | link.line.Stand.Done f2 =>
        match f2 with
        | coordinator.Finished.Key «name» =>
          ok (core.result.Result.Ok (),
            {
              self
                with
                steps := o1,
                done := (some coordinator.Turn.Stored),
                «name» := (some «name»),
                found := f1
            })
        | coordinator.Finished.Batch rid digest attempts =>
          ok (core.result.Result.Ok (),
            {
              self
                with
                steps := o1,
                done := (some coordinator.Turn.Ready),
                ready := (some { rid, digest, attempts }),
                found := f1
            })
        | coordinator.Finished.Signing signatures =>
          ok (core.result.Result.Ok (),
            {
              self
                with
                steps := o1,
                done := (some (coordinator.Turn.Signed signatures)),
                found := f1
            })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame End) residual
      ok (r1, { self with steps := o1, found := f1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame End) residual
    ok (r1, { self with steps := o1 })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::end_with_batch]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.end_with_batch
  (self : coordinator.Coordinator) : Result coordinator.Coordinator := do
  let b ← coordinator.channel.Flag.raised_apart self.failed
  if b
  then
    let f ← coordinator.nothing
    ok { self with steps := none, round := none, found := f }
  else ok self

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::turn]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.turn
  (self : coordinator.Coordinator) :
  Result ((core.result.Result coordinator.Turn End) × coordinator.Coordinator)
  := do
  let self1 ← coordinator.Coordinator.end_with_batch self
  if self1.opened = 0#usize
  then
    let b := core.option.Option.is_some self1.steps
    if b
    then
      let (r, self2) ← coordinator.Coordinator.run_on self1 none
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b1 := core.option.Option.is_some self2.round
        if b1
        then
          let b2 := core.option.Option.is_some self2.steps
          if b2
          then ok (core.result.Result.Ok coordinator.Turn.Round, self2)
          else
            let (o, o1) := core.option.Option.take self2.done
            let r1 ← core.option.Option.ok_or o End.NoRun
            ok (r1, { self2 with done := o1 })
        else
          let (o, o1) := core.option.Option.take self2.done
          let r1 ← core.option.Option.ok_or o End.NoRun
          ok (r1, { self2 with done := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            coordinator.Turn (core.convert.FromSame End) residual
        ok (r1, self2)
    else
      let b1 := core.option.Option.is_some self1.round
      if b1
      then
        let b2 := core.option.Option.is_some self1.steps
        if b2
        then ok (core.result.Result.Ok coordinator.Turn.Round, self1)
        else
          let (o, o1) := core.option.Option.take self1.done
          let r ← core.option.Option.ok_or o End.NoRun
          ok (r, { self1 with done := o1 })
      else
        let (o, o1) := core.option.Option.take self1.done
        let r ← core.option.Option.ok_or o End.NoRun
        ok (r, { self1 with done := o1 })
  else
    let b := core.option.Option.is_some self1.round
    if b
    then
      let b1 := core.option.Option.is_some self1.steps
      if b1
      then ok (core.result.Result.Ok coordinator.Turn.Round, self1)
      else
        let (o, o1) := core.option.Option.take self1.done
        let r ← core.option.Option.ok_or o End.NoRun
        ok (r, { self1 with done := o1 })
    else
      let (o, o1) := core.option.Option.take self1.done
      let r ← core.option.Option.ok_or o End.NoRun
      ok (r, { self1 with done := o1 })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::name]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.impl.name
  (self : coordinator.Coordinator) :
  Result (Option (Array Std.U8 64#usize))
  := do
  ok self.name

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::quorum]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.impl.quorum
  (self : coordinator.Coordinator) : Result quorum.Quorum := do
  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::round]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.impl.round
  (self : coordinator.Coordinator) : Result Std.Usize := do
  ok self.opened

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::owing]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.owing
  (self : coordinator.Coordinator) : Result (alloc.vec.Vec Std.Usize) := do
  let b ← coordinator.channel.Flag.raised_apart self.failed
  if b
  then ok (alloc.vec.Vec.new Std.Usize)
  else
    match self.inquiry with
    | none =>
      match self.round with
      | none => ok (alloc.vec.Vec.new Std.Usize)
      | some round => coordinator.Round.owing round
    | some inquiry => replay.Inquiry.owing inquiry

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::readers]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.impl.readers
  (self : coordinator.Coordinator) :
  Result (core.ops.range.Range Std.Usize)
  := do
  ok self.readers

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::note]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.note
  (self : coordinator.Coordinator) (place : Std.Usize) (answer : Slice Std.U8)
  :
  Result ((core.result.Result (Option (alloc.vec.Vec link.Reply)) End) ×
    coordinator.Coordinator)
  := do
  let s := alloc.vec.Vec.deref self.noted
  let b ← core.slice.Slice.contains core.cmp.PartialEqUsize s place
  if b
  then ok (core.result.Result.Err End.NoRun, self)
  else
    let v ← alloc.vec.Vec.push self.noted place
    let f ← coordinator.channel.Flag.raise self.failed
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.whole
    let f1 ← coordinator.blame q place answer self.found
    let (o, o1) := core.option.Option.take self.round
    let r ← core.option.Option.ok_or o End.BadMessage
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool)
          val.taken place
      let v1 := index_mut_back true
      let b1 ← coordinator.Round.whole { val with taken := v1 }
      if b1
      then
        ok (core.result.Result.Err End.BadMessage,
          {
            self
              with
              steps := none,
              round := o1,
              done := none,
              ready := none,
              log := none,
              found := f1,
              noted := v,
              failed := f
          })
      else
        ok (core.result.Result.Ok none,
          {
            self
              with
              steps := none,
              round := (some { val with taken := v1 }),
              done := none,
              ready := none,
              log := none,
              found := f1,
              noted := v,
              failed := f
          })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Option (alloc.vec.Vec link.Reply)) (core.convert.FromSame End)
          residual
      ok (r1,
        {
          self
            with
            steps := none,
            round := o1,
            done := none,
            ready := none,
            log := none,
            found := f1,
            noted := v,
            failed := f
        })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::fail]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.fail
  (self : coordinator.Coordinator) («end» : End) :
  Result (End × coordinator.Coordinator)
  := do
  let f ← coordinator.channel.Flag.raise self.failed
  let (o, o1) := core.option.Option.take self.log
  match o with
  | none => ok («end», { self with log := o1, inquiry := none, failed := f })
  | some log =>
    if self.opened > 1#usize
    then
      let b ← alloc.vec.Vec.is_empty Global self.found.cheaters
      if b
      then
        let i ← replay.Inquiry.new log
        ok («end», { self with log := o1, inquiry := (some i), failed := f })
      else ok («end», { self with log := o1, inquiry := none, failed := f })
    else ok («end», { self with log := o1, inquiry := none, failed := f })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::receive]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.receive
  (self : coordinator.Coordinator) (round : coordinator.Round) :
  Result ((core.result.Result (alloc.vec.Vec link.Reply) End) ×
    coordinator.Coordinator)
  := do
  let b := core.option.Option.is_none self.steps
  if b
  then ok (core.result.Result.Err End.BadMessage, self)
  else
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
    let s := alloc.vec.Vec.deref round.fields
    let s1 ← wire.readers s
    let readers ← quorum.Quorum.places q s1
    let told ← coordinator.Round.told round
    let r ← coordinator.Round.replies round self.opened
    match r with
    | core.result.Result.Ok formed =>
      let (inbound, replies) := formed
      let o ←
        match self.log with
        | none => ok none
        | some log =>
          do
          let s2 := alloc.vec.Vec.deref replies
          let log1 ← replay.Log.received log inbound told s2
          ok (some log1)
      let (r1, self1) ←
        coordinator.Coordinator.run_on { self with log := o } (some inbound)
      match r1 with
      | core.result.Result.Ok _ =>
        if self.last
        then
          ok (core.result.Result.Ok (alloc.vec.Vec.new link.Reply),
            { self1 with readers })
        else ok (core.result.Result.Ok replies, { self1 with readers })
      | core.result.Result.Err «end» =>
        let (e, self2) ← coordinator.Coordinator.fail self1 «end»
        ok (core.result.Result.Err e, self2)
    | core.result.Result.Err «end» =>
      let (e, self1) ←
        coordinator.Coordinator.fail { self with steps := none } «end»
      ok (core.result.Result.Err e, self1)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::take]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.take
  (self : coordinator.Coordinator) (place : Std.Usize) (message : Slice Std.U8)
  :
  Result ((core.result.Result (Option (alloc.vec.Vec link.Reply)) End) ×
    coordinator.Coordinator)
  := do
  let self1 ← coordinator.Coordinator.end_with_batch self
  let (o, o1) := core.option.Option.take self1.round
  let r ← core.option.Option.ok_or o End.NoRun
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (taken, val1) ← coordinator.Round.take val place message
    let b ← core.result.Result.is_ok taken
    let (o2, o3, round) ←
      if b
      then
        do
        let b1 ← coordinator.Round.sends val1 place
        if b1
        then
          let (o4, r1) ←
            match self1.log with
            | none => ok (none, val1)
            | some log =>
              do
              let s := alloc.vec.Vec.deref val1.fields
              let q ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                  self1.quorum
              let a ← replay.untagged s q place message
              let log1 ← replay.Log.impl.sent log place a
              ok (some log1, val1)
          ok (o1, o4, r1)
        else ok (o1, self1.log, val1)
      else ok (o1, self1.log, val1)
    let b1 ← core.result.Result.is_ok taken
    if b1
    then
      let b2 ← coordinator.Round.whole round
      if b2
      then
        let (r1, self2) ←
          coordinator.Coordinator.receive { self1 with round := o2, log := o3 }
            round
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          ok (core.result.Result.Ok (some val2), self2)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (Option (alloc.vec.Vec link.Reply)) (core.convert.FromSame End)
              residual
          ok (r2, self2)
      else
        match taken with
        | core.result.Result.Ok _ =>
          ok (core.result.Result.Ok none,
            { self1 with round := (some round), log := o3 })
        | core.result.Result.Err e =>
          match e with
          | End.Failed _ =>
            ok (core.result.Result.Err e,
              { self1 with round := (some round), log := o3 })
          | End.FewCandidates =>
            ok (core.result.Result.Err End.FewCandidates,
              { self1 with round := (some round), log := o3 })
          | End.Disk =>
            ok (core.result.Result.Err End.Disk,
              { self1 with round := (some round), log := o3 })
          | End.Source =>
            ok (core.result.Result.Err End.Source,
              { self1 with round := (some round), log := o3 })
          | End.BadMessage =>
            let q ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
            let b3 ← task.Kind.is_batch q.kind
            if b3
            then
              coordinator.Coordinator.note
                { self1 with round := (some round), log := o3 } place message
            else
              ok (core.result.Result.Err End.BadMessage,
                { self1 with round := (some round), log := o3 })
          | End.NoRun =>
            ok (core.result.Result.Err End.NoRun,
              { self1 with round := (some round), log := o3 })
          | End.Disclosed =>
            ok (core.result.Result.Err End.Disclosed,
              { self1 with round := (some round), log := o3 })
    else
      match taken with
      | core.result.Result.Ok _ =>
        ok (core.result.Result.Ok none,
          { self1 with round := (some round), log := o3 })
      | core.result.Result.Err e =>
        match e with
        | End.Failed _ =>
          ok (core.result.Result.Err e,
            { self1 with round := (some round), log := o3 })
        | End.FewCandidates =>
          ok (core.result.Result.Err End.FewCandidates,
            { self1 with round := (some round), log := o3 })
        | End.Disk =>
          ok (core.result.Result.Err End.Disk,
            { self1 with round := (some round), log := o3 })
        | End.Source =>
          ok (core.result.Result.Err End.Source,
            { self1 with round := (some round), log := o3 })
        | End.BadMessage =>
          let q ←
            alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
          let b2 ← task.Kind.is_batch q.kind
          if b2
          then
            coordinator.Coordinator.note
              { self1 with round := (some round), log := o3 } place message
          else
            ok (core.result.Result.Err End.BadMessage,
              { self1 with round := (some round), log := o3 })
        | End.NoRun =>
          ok (core.result.Result.Err End.NoRun,
            { self1 with round := (some round), log := o3 })
        | End.Disclosed =>
          ok (core.result.Result.Err End.Disclosed,
            { self1 with round := (some round), log := o3 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (Option (alloc.vec.Vec link.Reply)) (core.convert.FromSame End)
        residual
    ok (r1, { self1 with round := o1 })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::asks_disclosure]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.asks_disclosure
  (self : coordinator.Coordinator) : Result Bool := do
  ok (core.option.Option.is_some self.inquiry)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::take_disclosure]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.take_disclosure
  (self : coordinator.Coordinator) (place : Std.Usize)
  (disclosure : Slice Std.U8) :
  Result ((core.result.Result Unit End) × coordinator.Coordinator)
  := do
  match self.inquiry with
  | none => ok (core.result.Result.Err End.NoRun, self)
  | some inquiry =>
    let (r, inquiry1) ← replay.Inquiry.take inquiry place disclosure
    ok (r, { self with inquiry := (some inquiry1) })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::take_complaint]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.take_complaint
  (self : coordinator.Coordinator) (place : Std.Usize)
  (complaint : Slice Std.U8) :
  Result ((core.result.Result Unit End) × coordinator.Coordinator)
  := do
  let self1 ← coordinator.Coordinator.end_with_batch self
  if self1.opened = 0#usize
  then ok (core.result.Result.Err End.NoRun, self1)
  else
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
    let b ← task.Kind.is_batch q.kind
    if b
    then
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
      let i ← quorum.Quorum.len q1
      if place >= i
      then ok (core.result.Result.Err End.NoRun, self1)
      else
        let b1 := core.option.Option.is_some self1.inquiry
        if b1
        then coordinator.Coordinator.take_disclosure self1 place complaint
        else
          let b2 := core.option.Option.is_none self1.round
          if b2
          then
            let b3 ← alloc.vec.Vec.is_empty Global self1.noted
            if b3
            then ok (core.result.Result.Err End.NoRun, self1)
            else
              let (o, committed) ←
                match self1.round with
                | none => ok (none, false)
                | some round =>
                  do
                  let q2 ←
                    alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                      self1.quorum
                  let s := alloc.vec.Vec.deref round.fields
                  let s1 ← wire.readers s
                  let readers ← quorum.Quorum.places q2 s1
                  let unread : Bool ←
                    if place < readers.start
                    then ok true
                    else ok (place >= readers.end)
                  let i1 := alloc.vec.Vec.len round.taken
                  let b4 : Bool ←
                    if place < i1
                    then
                      do
                      let b5 ←
                        alloc.vec.Vec.index
                          (core.slice.index.SliceIndexUsizeSlice Bool)
                          round.taken place
                      if b5
                      then ok unread
                      else ok false
                    else ok false
                  ok (self1.round, b4)
              let q2 ←
                alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                  self1.quorum
              let b4 ← quorum.Quorum.is_helper q2 place
              if b4
              then
                if committed
                then
                  ok (core.result.Result.Err End.NoRun,
                    { self1 with round := o })
                else
                  let (r, self2) ←
                    coordinator.Coordinator.note { self1 with round := o }
                      place complaint
                  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                  match cf with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    ok (core.result.Result.Ok (), self2)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r1 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        Unit (core.convert.FromSame End) residual
                    ok (r1, self2)
              else
                let (r, self2) ←
                  coordinator.Coordinator.note { self1 with round := o } place
                    complaint
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                match cf with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok (), self2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r1 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame End) residual
                  ok (r1, self2)
          else
            let (o, committed) ←
              match self1.round with
              | none => ok (none, false)
              | some round =>
                do
                let q2 ←
                  alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global
                    self1.quorum
                let s := alloc.vec.Vec.deref round.fields
                let s1 ← wire.readers s
                let readers ← quorum.Quorum.places q2 s1
                let unread : Bool ←
                  if place < readers.start
                  then ok true
                  else ok (place >= readers.end)
                let i1 := alloc.vec.Vec.len round.taken
                let b3 : Bool ←
                  if place < i1
                  then
                    do
                    let b4 ←
                      alloc.vec.Vec.index
                        (core.slice.index.SliceIndexUsizeSlice Bool)
                        round.taken place
                    if b4
                    then ok unread
                    else ok false
                  else ok false
                ok (self1.round, b3)
            let q2 ←
              alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self1.quorum
            let b3 ← quorum.Quorum.is_helper q2 place
            if b3
            then
              if committed
              then
                ok (core.result.Result.Err End.NoRun,
                  { self1 with round := o })
              else
                let (r, self2) ←
                  coordinator.Coordinator.note { self1 with round := o } place
                    complaint
                let cf ← core.result.Result.Insts.CoreOpsTry.branch r
                match cf with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  ok (core.result.Result.Ok (), self2)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r1 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      Unit (core.convert.FromSame End) residual
                  ok (r1, self2)
            else
              let (r, self2) ←
                coordinator.Coordinator.note { self1 with round := o } place
                  complaint
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (), self2)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame End) residual
                ok (r1, self2)
    else ok (core.result.Result.Err End.NoRun, self1)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::failed]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.impl.failed
  (self : coordinator.Coordinator) : Result Bool := do
  coordinator.channel.Flag.raised self.failed

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::take_last]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.take_last
  (self : coordinator.Coordinator) (place : Std.Usize)
  (complaint : Slice Std.U8) :
  Result ((core.result.Result Unit End) × coordinator.Coordinator)
  := do
  let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.quorum
  let i ← quorum.Quorum.len q
  if place >= i
  then ok (core.result.Result.Err End.NoRun, self)
  else
    let b ← alloc.vec.Vec.is_empty Global self.noted
    if b
    then
      let b1 ← coordinator.Coordinator.impl.failed self
      if b1
      then ok (core.result.Result.Err End.NoRun, self)
      else
        let shown ← coordinator.nothing
        let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.whole
        let shown1 ← coordinator.blame q1 place complaint shown
        let b2 ← alloc.vec.Vec.is_empty Global shown1.pairs
        if b2
        then ok (core.result.Result.Err End.NoRun, self)
        else
          let b3 ← alloc.vec.Vec.is_empty Global self.noted
          if b3
          then
            let f ← coordinator.channel.Flag.raise self.failed
            let b4 ← coordinator.channel.Flag.raised_apart f
            if b4
            then
              ok (core.result.Result.Err End.NoRun, { self with failed := f })
            else
              let (r, self1) ←
                coordinator.Coordinator.note { self with failed := f } place
                  complaint
              let cf ← core.result.Result.Insts.CoreOpsTry.branch r
              match cf with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                ok (core.result.Result.Ok (), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r1 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    Unit (core.convert.FromSame End) residual
                ok (r1, self1)
          else
            let (r, self1) ← coordinator.Coordinator.note self place complaint
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame End) residual
              ok (r1, self1)
    else
      let shown ← coordinator.nothing
      let q1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self.whole
      let shown1 ← coordinator.blame q1 place complaint shown
      let b1 ← alloc.vec.Vec.is_empty Global shown1.pairs
      if b1
      then ok (core.result.Result.Err End.NoRun, self)
      else
        let b2 ← alloc.vec.Vec.is_empty Global self.noted
        if b2
        then
          let f ← coordinator.channel.Flag.raise self.failed
          let b3 ← coordinator.channel.Flag.raised_apart f
          if b3
          then ok (core.result.Result.Err End.NoRun, { self with failed := f })
          else
            let (r, self1) ←
              coordinator.Coordinator.note { self with failed := f } place
                complaint
            let cf ← core.result.Result.Insts.CoreOpsTry.branch r
            match cf with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r1 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  Unit (core.convert.FromSame End) residual
              ok (r1, self1)
        else
          let (r, self1) ← coordinator.Coordinator.note self place complaint
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            ok (core.result.Result.Ok (), self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame End) residual
            ok (r1, self1)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::noted]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.impl.noted
  (self : coordinator.Coordinator) : Result Bool := do
  let b ← alloc.vec.Vec.is_empty Global self.noted
  ok (¬ b)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::found]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.impl.found
  (self : coordinator.Coordinator) :
  Result (plan.Finding × coordinator.Coordinator)
  := do
  let f ← coordinator.nothing
  let (f1, f2) := core.mem.replace self.found f
  ok (f1, { self with found := f2 })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::finding_on]: loop body 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop_body]
def _root_.moulin_majority_full.coordinator.Coordinator.finding_on_loop.body
  (a : alloc.sync.Arc quorum.Quorum) (owing : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (found : plan.Finding) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × plan.Finding)
    plan.Finding)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done found)
  | some k =>
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        owing k
    let i1 ← quorum.Quorum.point q i
    let v ← alloc.vec.Vec.push found.silent i1
    ok (cont (iter1, { found with silent := v }))

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::finding_on]: loop 0:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
@[rust_loop]
def _root_.moulin_majority_full.coordinator.Coordinator.finding_on_loop
  (iter : core.ops.range.Range Std.Usize) (a : alloc.sync.Arc quorum.Quorum)
  (owing : alloc.vec.Vec Std.Usize) (found : plan.Finding) :
  Result plan.Finding
  := do
  loop
    (fun (iter1, found1) => coordinator.Coordinator.finding_on_loop.body a
      owing iter1 found1)
    (iter, found)

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::finding_on]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.finding_on
  {S : Type} (replaySidesInst : replay.Sides S)
  (self : coordinator.Coordinator) (late : Bool) (sides : S) :
  Result (plan.Finding × coordinator.Coordinator)
  := do
  let v ← coordinator.Coordinator.owing self
  let b ← alloc.vec.Vec.is_empty Global v
  let self1 ←
    if b
    then ok self
    else
      do
      let f ← coordinator.channel.Flag.raise self.failed
      ok { self with failed := f }
  let self2 ← coordinator.Coordinator.end_with_batch self1
  let owing ← coordinator.Coordinator.owing self2
  let (found, self3) ← coordinator.Coordinator.impl.found self2
  let (o, o1) := core.option.Option.take self3.inquiry
  let found1 ←
    match o with
    | none => ok found
    | some inquiry => replay.Inquiry.finding replaySidesInst inquiry sides
  if late
  then
    let i := alloc.vec.Vec.len owing
    let found2 ←
      coordinator.Coordinator.finding_on_loop { start := 0#usize, «end» := i }
        self3.quorum owing found1
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self3.quorum
    let b1 ← task.Kind.is_batch q.kind
    if b1
    then
      ok (found2,
        {
          self3
            with
            steps := none,
            round := none,
            done := none,
            ready := none,
            opened := 0#usize,
            log := none,
            inquiry := o1
        })
    else
      let found3 ← coordinator.nothing
      ok (found3,
        {
          self3
            with
            steps := none,
            round := none,
            done := none,
            ready := none,
            opened := 0#usize,
            log := none,
            inquiry := o1
        })
  else
    let q ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global self3.quorum
    let b1 ← task.Kind.is_batch q.kind
    if b1
    then
      ok (found1,
        {
          self3
            with
            steps := none,
            round := none,
            done := none,
            ready := none,
            opened := 0#usize,
            log := none,
            inquiry := o1
        })
    else
      let found2 ← coordinator.nothing
      ok (found2,
        {
          self3
            with
            steps := none,
            round := none,
            done := none,
            ready := none,
            opened := 0#usize,
            log := none,
            inquiry := o1
        })

/-- [moulin_majority_full::coordinator::{moulin_majority_full::coordinator::Coordinator}::finding]:
    Source: 'moulin/majority-full/src/coordinator.rs' -/
def _root_.moulin_majority_full.coordinator.Coordinator.finding
  (self : coordinator.Coordinator) (late : Bool) :
  Result (plan.Finding × coordinator.Coordinator)
  := do
  coordinator.Coordinator.finding_on
    replay.InTurn.Insts.Moulin_majority_fullReplaySides self late ()

end moulin_majority_full
