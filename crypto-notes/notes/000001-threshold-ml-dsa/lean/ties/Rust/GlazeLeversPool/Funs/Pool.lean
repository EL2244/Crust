-- Written by code/translate.sh from the crate glaze-lasting-levers. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLeversPool.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLeversPool.Funs.CoreSrcArrayEquality
import Rust.GlazeLeversPool.Funs.CoreSrcOption
import Rust.GlazeLeversPool.Funs.ZeroizeSrcLib
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_levers

variable [X : Ext]

/-- [glaze_lasting_levers::pool::moved]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.moved (x : moulin_core.field.Fp) : Result glaze_proof.field.Fp := do
  let i ← moulin_core.field.Fp.value x
  glaze_proof.field.Fp.new i

/-- [glaze_lasting_levers::pool::DESIGN]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_levers.pool.DESIGN : Array Std.U8 8#usize :=
  Array.make 8#usize [
    103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 108#u8, 118#u8
    ]

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::task]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Request.task_loop0.body
  (counts : Array Std.Usize 8#usize) (iter : core.ops.range.Range Std.Usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done bytes)
  | some i =>
    let i1 ← Array.index_usize counts i
    let i2 ← lift (UScalar.cast .U32 i1)
    let a ← lift (core.num.U32.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::task]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Request.task_loop0
  (iter : core.ops.range.Range Std.Usize) (counts : Array Std.Usize 8#usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => pool.Request.task_loop0.body counts iter1 bytes1)
    (iter, bytes)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::task]: loop body 1:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Request.task_loop1.body
  (v : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (signers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signers)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let i2 ← i1 + 1#usize
    let i3 ← lift (UScalar.cast .U8 i2)
    let signers1 ← alloc.vec.Vec.push signers i3
    ok (cont (iter1, signers1))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::task]: loop 1:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Request.task_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (signers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, signers1) => pool.Request.task_loop1.body v iter1 signers1)
    (iter, signers)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::task]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.task (self : pool.Request) : Result moulin_mpc.task.Task := do
  let i ← class.Class.number self.plan.class
  let class1 ← lift (UScalar.cast .Usize i)
  let tree ← lift (UScalar.cast_fromBool .Usize self.layout.tree)
  let ahead ← lift (UScalar.cast_fromBool .Usize self.ahead)
  let bytes := alloc.vec.Vec.with_capacity Std.U8 32#usize
  let «name» := Array.repeat 64#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 8#usize [
        self.layout.blocks, self.layout.per_block, self.layout.groups,
        self.layout.chain, self.layout.index, tree, class1, ahead
        ]))
  let i1 := Slice.len s
  let bytes1 ←
    pool.Request.task_loop0 { start := 0#usize, «end» := i1 }
      (Array.make 8#usize [
        self.layout.blocks, self.layout.per_block, self.layout.groups,
        self.layout.chain, self.layout.index, tree, class1, ahead
        ]) bytes
  let s1 := alloc.vec.Vec.deref bytes1
  let a ← lift (core.num.U64.to_le_bytes self.far)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice self.name)
  let s4 ← lift (Array.to_slice self.store)
  let a1 ← glaze_lasting_samples.params.Form.bytes self.form
  let s5 ← lift (Array.to_slice a1)
  let s6 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, s4, s5 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-levers/pool-task") s6
  let (s7, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
  let (_, s8) ← glaze.draw.Draw.fill d s7
  let i2 := alloc.vec.Vec.len self.set
  let signers := alloc.vec.Vec.with_capacity Std.U8 i2
  let i3 := alloc.vec.Vec.len self.set
  let name1 := to_slice_mut_back s8
  let signers1 ←
    pool.Request.task_loop1 { start := 0#usize, «end» := i3 } self.set signers
  ok
    {
      design := pool.DESIGN,
      kind := moulin_mpc.task.Kind.Batch,
      attempts := 0#u8,
      committee := self.key,
      signers := signers1,
      «name» := (some name1),
      resharing := none
    }

/-- [glaze_lasting_levers::pool::{impl core::clone::Clone for glaze_lasting_levers::pool::Request}::clone]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.Insts.CoreCloneClone.clone
  (self : pool.Request) : Result pool.Request := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.set
  let l ← layout.Layout.Insts.CoreCloneClone.clone self.layout
  let p ← session.Plan.Insts.CoreCloneClone.clone self.plan
  let n ←
    glaze_lasting_samples.relation.Numbers.Insts.CoreCloneClone.clone
      self.numbers
  let i ← lift (core.clone.impls.CloneU64.clone self.far)
  let b ← lift (core.clone.impls.CloneBool.clone self.ahead)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.key
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.name
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.store
  let f ←
    glaze_lasting_samples.params.Form.Insts.CoreCloneClone.clone self.form
  ok
    {
      set := v,
      layout := l,
      plan := p,
      numbers := n,
      far := i,
      ahead := b,
      key := a,
      «name» := a1,
      store := a2,
      form := f
    }

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::entry]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.entry (self : pool.Request) : Result Std.Usize := do
  let i ← glaze_lasting.strings.SHORT * self.layout.blocks
  i + 64#usize

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::stage]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.stage
  (self : pool.Request) (round : Std.Usize) : Result pool.Stage := do
  let b : Bool ←
    if round > 2#usize
    then class.Class.hashed self.plan.class
    else ok false
  let i ← lift (UScalar.cast_fromBool .Usize b)
  let «at» ← round + i
  let s ←
    lift (Array.to_slice
      (Array.make 5#usize [
        pool.Stage.Nonces, pool.Stage.Upload, pool.Stage.Toss,
        pool.Stage.Project, pool.Stage.Early
        ]))
  let i1 := Slice.len s
  if «at» < i1
  then
    Array.index_usize
      (Array.make 5#usize [
        pool.Stage.Nonces, pool.Stage.Upload, pool.Stage.Toss,
        pool.Stage.Project, pool.Stage.Early
        ]) «at»
  else ok pool.Stage.Chain

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::fields]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.fields
  (self : pool.Request) (round : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  let i ← pool.Request.entry self
  let v ← moulin_core.pack.Vector.bytes i
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let listed ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s
  let s1 ← pool.Request.stage self round
  let (self1, out, more) ←
    match s1 with
    | pool.Stage.Nonces =>
      do
      let v1 ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
      ok (self, v1, none)
    | pool.Stage.Upload =>
      do
      let f ← moulin_mpc.rounds.commitments 1#usize
      let y ←
        lift (Std.Array.to_slice (Array.make 2#usize [ f, listed ] : Array
          moulin_mpc.wire.Field 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (self, ret, some session.Step.Listed)
    | pool.Stage.Toss =>
      do
      let i1 ← 64#usize + glaze_lasting.strings.SECRET
      let v1 ← moulin_core.pack.Vector.bytes i1
      let s2 ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
      let echo ←
        moulin_mpc.wire.Field.new (moulin_mpc.wire.Route.Echo
          (moulin_mpc.labels.Echo.Toss 1#u8)) s2
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ echo ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let b ← class.Class.hashed self.plan.class
      let o ← if b
              then ok (some session.Step.Project)
              else ok none
      ok (self, ret, o)
    | pool.Stage.Project =>
      ok (self, alloc.vec.Vec.new moulin_mpc.wire.Field, some
        session.Step.Project)
    | pool.Stage.Early =>
      ok (self, alloc.vec.Vec.new moulin_mpc.wire.Field, some
        session.Step.Early)
    | pool.Stage.Chain =>
      ok (self, alloc.vec.Vec.new moulin_mpc.wire.Field, none)
  match more with
  | none => ok out
  | some step =>
    let v1 ← session.fields step self1.plan
    let (out1, _) ← alloc.vec.Vec.append Global out v1
    ok out1

/-- [glaze_lasting_levers::pool::{impl core::cmp::PartialEq<glaze_lasting_levers::pool::Stage> for glaze_lasting_levers::pool::Stage}::eq]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Stage.Insts.CoreCmpPartialEqStage.eq
  (self : pool.Stage) (other : pool.Stage) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::cmp::PartialEq<glaze_lasting_levers::pool::Stage> for glaze_lasting_levers::pool::Stage}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
impl_def pool.Stage.Insts.CoreCmpPartialEqStage : core.cmp.PartialEq pool.Stage
  pool.Stage := {
  eq := pool.Stage.Insts.CoreCmpPartialEqStage.eq
  ne := core.cmp.PartialEq.ne.trait_default
    pool.Stage.Insts.CoreCmpPartialEqStage
}

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::listed]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.listed
  (self : pool.Request) (group : glaze_joined.keys.Group) :
  Result Std.Usize
  := do
  let gp ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let i ← glaze_lasting.strings.depth gp.row.core.per_block
  let i1 ← glaze_lasting.strings.SHORT * i
  let i2 ← glaze_lasting_samples.relation.listed_bytes self.numbers
  i1 + i2

/-- [glaze_lasting_levers::pool::START]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.pool.START : Std.U8 := 16#u8

/-- [glaze_lasting_levers::pool::MOST_AHEAD]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.pool.MOST_AHEAD : Std.Usize := 4#usize

/-- [glaze_lasting_levers::pool::PIECE]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_levers.pool.PIECE : Std.Usize := 128#usize

/-- [glaze_lasting_levers::pool::{impl core::clone::Clone for glaze_lasting_levers::pool::Stage}::clone]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Stage.Insts.CoreCloneClone.clone
  (self : pool.Stage) : Result pool.Stage := do
  ok self

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::clone::Clone for glaze_lasting_levers::pool::Stage}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.pool.Stage.Insts.CoreCloneClone : core.clone.Clone pool.Stage := {
  clone := pool.Stage.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::marker::Copy for glaze_lasting_levers::pool::Stage}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.pool.Stage.Insts.CoreMarkerCopy : core.marker.Copy pool.Stage := {
  cloneInst := pool.Stage.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::marker::StructuralPartialEq for glaze_lasting_levers::pool::Stage}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.pool.Stage.Insts.CoreMarkerStructuralPartialEq :
  core.marker.StructuralPartialEq pool.Stage := {
}

/-- [glaze_lasting_levers::pool::{impl core::cmp::Eq for glaze_lasting_levers::pool::Stage}::assert_fields_are_eq]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Stage.Insts.CoreCmpEq.assert_fields_are_eq
  (self : pool.Stage) : Result Unit := do
  ok ()

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::cmp::Eq for glaze_lasting_levers::pool::Stage}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.pool.Stage.Insts.CoreCmpEq : core.cmp.Eq pool.Stage := {
  partialEqInst := pool.Stage.Insts.CoreCmpPartialEqStage
  assert_fields_are_eq := pool.Stage.Insts.CoreCmpEq.assert_fields_are_eq
}

/-- [glaze_lasting_levers::pool::{impl core::clone::Clone for glaze_lasting_levers::pool::Levers}::clone]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Levers.Insts.CoreCloneClone.clone
  (self : pool.Levers) : Result pool.Levers := do
  ok self

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::clone::Clone for glaze_lasting_levers::pool::Levers}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.pool.Levers.Insts.CoreCloneClone : core.clone.Clone pool.Levers := {
  clone := pool.Levers.Insts.CoreCloneClone.clone
}

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::marker::Copy for glaze_lasting_levers::pool::Levers}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.pool.Levers.Insts.CoreMarkerCopy : core.marker.Copy pool.Levers := {
  cloneInst := pool.Levers.Insts.CoreCloneClone
}

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::clone::Clone for glaze_lasting_levers::pool::Request}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.pool.Request.Insts.CoreCloneClone : core.clone.Clone pool.Request := {
  clone := pool.Request.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting_levers::pool::numbers]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.numbers
  (group : glaze_joined.keys.Group) :
  Result glaze_lasting_samples.relation.Numbers
  := do
  let gp ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp1 ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let i ← glaze.params.Format.tau gp1.row.core.format
  let tau ← lift (UScalar.hcast .I64 i)
  ok
    {
      m0 := gp.follows.numbers.m0,
      m1 := gp.follows.numbers.m1,
      b := gp.follows.numbers.b,
      constant := gp.follows.numbers.constant,
      slack := gp.follows.numbers.slack,
      tau
    }

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::new]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Request.new_loop.body
  (set : Slice Std.Usize) (i : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i1 =>
    let i2 ← Slice.index_usize set i1
    let (iter2, b) ←
      if i2 < i
      then
        do
        let b1 : Bool ←
          if i1 = 0#usize
          then ok true
          else
            do
            let i3 ← i1 - 1#usize
            let i4 ← Slice.index_usize set i3
            let i5 ← Slice.index_usize set i1
            ok (i4 < i5)
        ok (iter1, b1)
      else ok (iter1, false)
    ok (cont (iter2, fits && b))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::new]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Request.new_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (i : Std.Usize) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => pool.Request.new_loop.body set i iter1 fits1)
    (iter, fits)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::new]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.new
  (group : glaze_joined.keys.Group) (store : Array Std.U8 64#usize)
  (form : glaze_lasting_samples.params.Form) (set : Slice Std.Usize)
  (blocks : Std.Usize) (groups : Std.Usize) (levers : pool.Levers) :
  Result (core.result.Result pool.Request glaze_lasting.error.Abort)
  := do
  let gp ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp1 ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let numbers ← pool.numbers group
  let b ←
    glaze_joined.form.Form.Insts.CoreCmpPartialEqForm.eq gp1.row.form
      glaze_joined.form.Form.PLAIN
  let (row, fits) ←
    if b
    then
      do
      let i := Slice.len set
      let b1 : Bool ←
        if i = gp.row.core.signers
        then glaze_lasting_samples.relation.takes numbers
        else ok false
      ok (gp.row.core, b1)
    else ok (gp.row.core, false)
  let b1 : Bool ←
    if 2#usize <= row.t
    then
      let i := Slice.len set
      if row.t <= i
      then
        let i1 := Slice.len set
        ok (i1 <= glaze_lasting_samples.params.MOST_PARTIES)
      else ok false
    else ok false
  let i := Slice.len set
  let fits1 ←
    pool.Request.new_loop { start := 0#usize, «end» := i } set row.n (fits &&
      b1)
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Task fits1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let gp2 ←
      glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
    let layout1 ←
      layout.Layout.new row.per_block blocks groups row.chain gp2.row.comb
        levers.tree levers.class
    let r1 ← core.option.Option.ok_or layout1 glaze_lasting.error.Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (ahead, b2) ←
        if levers.ahead
        then
          do
          let i1 ← layout.Layout.rounds val
          ok (true, decide (i1 <= pool.MOST_AHEAD))
        else ok (false, true)
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let plan ← layout.Layout.plan val
        let gp3 ←
          glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
        let gp4 ←
          glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
        let gp5 ←
          glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
        let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
        ok (core.result.Result.Ok
          {
            set := v,
            layout := val,
            plan,
            numbers,
            far := gp5.follows.far,
            ahead,
            key := gp3.digest,
            «name» := gp4.name,
            store,
            form
          })
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Request (core.convert.FromSame glaze_lasting.error.Abort)
          residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Request (core.convert.FromSame glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pool.Request (core.convert.FromSame glaze_lasting.error.Abort) residual

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::set]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.impl.set
  (self : pool.Request) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.set)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Request}::counts]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Request.counts
  (self : pool.Request) : Result (Array Std.Usize 2#usize) := do
  ok (Array.make 2#usize [ self.layout.blocks, self.layout.groups ])

/-- [glaze_lasting_levers::pool::{impl core::ops::drop::Drop for glaze_lasting_levers::pool::Listed}::drop]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Listed.Insts.CoreOpsDropDrop.drop
  (self : pool.Listed) : Result pool.Listed := do
  let v ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.e
  let v1 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      4#usize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes)) self.mu
  let v2 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize
      32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
      self.seeds
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.secret
  ok { self with e := v, mu := v1, seeds := v2, secret := a }

/-- Trait implementation: [glaze_lasting_levers::pool::{impl core::ops::drop::Drop for glaze_lasting_levers::pool::Listed}]
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting_levers.pool.Listed.Insts.CoreOpsDropDrop : core.ops.drop.Drop pool.Listed := {
  drop := pool.Listed.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_lasting_levers::pool::due]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.due
  {T : Type} (x : Option T) :
  Result (core.result.Result T glaze_lasting.error.Abort)
  := do
  core.option.Option.ok_or x glaze_lasting.error.Abort.State

/-- [glaze_lasting_levers::pool::node]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.node
  (context : Slice Std.U8) (root : Array Std.U8 64#usize) :
  Result (Array Std.U8 48#usize)
  := do
  let out := Array.repeat 48#usize 0#u8
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) root
      { «end» := glaze_lasting.strings.SHORT }
  let s1 ← lift (Array.to_slice (Array.make 2#usize [ context, s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-samples/node") s1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut out)
  let (_, s3) ← glaze.draw.Draw.fill d s2
  ok (to_slice_mut_back s3)

/-- [glaze_lasting_levers::pool::names]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.names
  (group : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (loaded : glaze_lasting_samples.store.Loaded) (request : pool.Request) :
  Result Bool
  := do
  let kp ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 request.key
      kp.group
  let ours : Bool ←
    if b
    then
      do
      let gp ←
        glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
      let b1 ←
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 request.name
          gp.name
      if b1
      then
        let kp1 ←
          glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
        alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize
          request.set kp1.set
      else ok false
    else ok false
  let a ← glaze_lasting_samples.store.Loaded.name loaded
  let b1 ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a request.store
  let stored : Bool ←
    if b1
    then
      do
      let f ← glaze_lasting_samples.store.Loaded.form loaded
      glaze_lasting_samples.params.Form.Insts.CoreCmpPartialEqForm.eq f
        request.form
    else ok false
  if ours
  then
    if stored
    then
      let kp1 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      glaze_joined.form.Form.Insts.CoreCmpPartialEqForm.eq kp1.form
        glaze_joined.form.Form.PLAIN
    else ok false
  else ok false

/-- [glaze_lasting_levers::pool::tested]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.tested
  (group : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (loaded : glaze_lasting_samples.store.Loaded) (request : pool.Request)
  (task : Slice Std.U8) :
  Result (core.result.Result (glaze_lasting.member.Member ×
    moulin_mpc.task.Task × glaze_lasting.ext.Load) glaze_lasting.error.Abort)
  := do
  let r ← glaze_lasting_samples.member.of group key
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let expected ← pool.Request.task request
    let load ← glaze_lasting_samples.store.Loaded.load_name loaded
    let v ← moulin_mpc.task.Task.write expected
    let s := alloc.vec.Vec.deref v
    let b ← moulin_mpc.channel.same s task
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b1 ← pool.names group key loaded request
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let n ← pool.numbers group
        let b2 ←
          glaze_lasting_samples.relation.Numbers.Insts.CoreCmpPartialEqNumbers.eq
            request.numbers n
        let r3 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let b3 ← glaze_lasting_samples.store.Loaded.serves loaded val
          let r4 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b3
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s1 := alloc.vec.Vec.deref request.set
            let r5 ← glaze_lasting_samples.store.Loaded.admits loaded load s1
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (val, expected, load))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (glaze_lasting.member.Member × moulin_mpc.task.Task ×
                glaze_lasting.ext.Load) (core.convert.FromSame
                glaze_lasting.error.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (glaze_lasting.member.Member × moulin_mpc.task.Task ×
              glaze_lasting.ext.Load) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (glaze_lasting.member.Member × moulin_mpc.task.Task ×
            glaze_lasting.ext.Load) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (glaze_lasting.member.Member × moulin_mpc.task.Task ×
          glaze_lasting.ext.Load) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (glaze_lasting.member.Member × moulin_mpc.task.Task ×
        glaze_lasting.ext.Load) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (glaze_lasting.member.Member × moulin_mpc.task.Task ×
      glaze_lasting.ext.Load) (core.convert.FromSame glaze_lasting.error.Abort)
      residual

/-- [glaze_lasting_levers::pool::drawn]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.drawn_loop.body
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (parts : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × glaze.draw.Draw ×
    (zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize)))
    (zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done parts)
  | some i =>
    let (a, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        parts
    let (a1, index_mut_back) ← Array.index_mut_usize a i
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a1)
    let (d1, s1) ← glaze.draw.Draw.fill d s
    let a2 := to_slice_mut_back s1
    let a3 := index_mut_back a2
    let z := deref_mut_back a3
    ok (cont (iter1, d1, z))

/-- [glaze_lasting_levers::pool::drawn]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.drawn_loop
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (parts : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize)) :
  Result (zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize))
  := do
  loop
    (fun (iter1, d1, parts1) => pool.drawn_loop.body iter1 d1 parts1)
    (iter, d, parts)

/-- [glaze_lasting_levers::pool::drawn]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.drawn
  (key : glaze_joined.keys.Key) (task : Slice Std.U8) (count : Std.U64)
  (fresh : Array Std.U8 64#usize) :
  Result (zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize))
  := do
  let asked ← alloc.slice.Slice.to_vec core.clone.CloneU8 task
  let a ← lift (core.num.U64.to_le_bytes count)
  let s ← lift (Array.to_slice a)
  let asked1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 asked s
  let s1 := alloc.vec.Vec.deref asked1
  let s2 ← lift (Array.to_slice fresh)
  let a1 ← glaze_joined.keys.Key.hedge key pool.START s1 s2
  let seed ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 64#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a1
  let a2 ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
  let s3 ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a2 ()
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ s3 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-samples/pool-coins") s4
  let a3 := Array.repeat 64#usize 0#u8
  let a4 := Array.repeat 4#usize a3
  let parts ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) a4
  pool.drawn_loop { start := 0#usize, «end» := 4#usize } d parts

/-- [glaze_lasting_levers::pool::padded]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.padded_loop0.body
  (layout1 : layout.Layout) (session1 : session.Session)
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some k =>
    let s ← session.Session.impl.slots session1
    let i ← layout.Layout.plain layout1 k
    let f ← Slice.index_usize s i
    let shares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares f
    ok (cont (iter1, shares1))

/-- [glaze_lasting_levers::pool::padded]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.padded_loop0
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (session1 : session.Session)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => pool.padded_loop0.body layout1 session1 iter1
      shares1)
    (iter, shares)

/-- [glaze_lasting_levers::pool::padded]: loop body 1:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.padded_loop1.body
  (layout1 : layout.Layout) (session1 : session.Session)
  (iter : core.ops.range.Range Std.Usize)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done shares)
  | some x =>
    let s ← session.Session.impl.slots session1
    let i ← x / 4#usize
    let i1 ← x % 4#usize
    let i2 ← layout.Layout.mu layout1 i i1
    let f ← Slice.index_usize s i2
    let shares1 ←
      moulin_core.secret.SecretVec.push
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes shares f
    ok (cont (iter1, shares1))

/-- [glaze_lasting_levers::pool::padded]: loop 1:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.padded_loop1
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (session1 : session.Session)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => pool.padded_loop1.body layout1 session1 iter1
      shares1)
    (iter, shares)

/-- [glaze_lasting_levers::pool::padded]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.padded
  (layout1 : layout.Layout) (blocks : Std.Usize) (session1 : session.Session)
  (sid : Array Std.U8 64#usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let coins ← layout.Layout.coins layout1
  let i ← 4#usize * blocks
  let i1 ← coins + i
  let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i1
  let shares ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
  let shares1 ←
    pool.padded_loop0 { start := 0#usize, «end» := coins } layout1 session1
      shares
  let i2 ← 4#usize * blocks
  let shares2 ←
    pool.padded_loop1 { start := 0#usize, «end» := i2 } layout1 session1
      shares1
  let s ← lift (Array.to_slice sid)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let (v1, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares2
  let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
  let s3 ←
    glaze_lasting.pairs.Pairs.add_zero_p session1.pairs (Rust.toStr
      "glaze-lasting/coin-pad") s1 s2
  let v2 := deref_mut_back1 s3
  ok (deref_mut_back v2)

/-- [glaze_lasting_levers::pool::add_squares]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.add_squares
  (layout1 : layout.Layout) (session1 : session.Session)
  (digest : Array Std.U8 64#usize) (b : Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let s ← session.Session.impl.products session1
  let shares ← program.squares layout1 b s
  let i ← lift (UScalar.cast .U32 b)
  let a ← lift (core.num.U32.to_le_bytes i)
  let s1 ← lift (Array.to_slice a)
  let s2 ← lift (Array.to_slice digest)
  let s3 ← lift (Array.to_slice (Array.make 2#usize [ s1, s2 ]))
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
  let (s4, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let s5 ←
    glaze_lasting.pairs.Pairs.add_zero_p session1.pairs (Rust.toStr
      "glaze-levers/square") s3 s4
  let v1 := deref_mut_back1 s5
  let shares1 := deref_mut_back v1
  let v2 ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares1
  let s6 := alloc.vec.Vec.deref v2
  moulin_core.secret.SecretVec.extend_from_slice
    moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out s6

/-- [glaze_lasting_levers::pool::all_squares]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.all_squares_loop.body
  (layout1 : layout.Layout) (session1 : session.Session)
  (digest : Array Std.U8 64#usize) (blocks : Slice Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done out)
  | some i =>
    let i1 ← Slice.index_usize blocks i
    let out1 ← pool.add_squares layout1 session1 digest i1 out
    ok (cont (iter1, out1))

/-- [glaze_lasting_levers::pool::all_squares]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.all_squares_loop
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (session1 : session.Session) (digest : Array Std.U8 64#usize)
  (blocks : Slice Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, out1) => pool.all_squares_loop.body layout1 session1 digest
      blocks iter1 out1)
    (iter, out)

/-- [glaze_lasting_levers::pool::all_squares]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.all_squares
  (layout1 : layout.Layout) (session1 : session.Session)
  (digest : Array Std.U8 64#usize) (blocks : Slice Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i := Slice.len blocks
  pool.all_squares_loop { start := 0#usize, «end» := i } layout1 session1
    digest blocks out

/-- [glaze_lasting_levers::pool::add_openings]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.add_openings
  (program1 : Option program.Program)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (Bool × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  match program1 with
  | none => ok (false, out)
  | some program2 =>
    let o ← program.Program.next program2
    match o with
    | none => ok (false, out)
    | some shares =>
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
      let s := alloc.vec.Vec.deref v
      let out1 ←
        moulin_core.secret.SecretVec.extend_from_slice
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out s
      ok (true, out1)

/-- [glaze_lasting_levers::pool::all_openings]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.all_openings_loop.body
  (programs : Slice (Option program.Program))
  (running : Slice (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (runs : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) × Bool)
    (Bool × (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (runs, out))
  | some i =>
    let a ← Slice.index_usize running i
    let i1 ← Array.index_usize a 0#usize
    let o1 ← Slice.index_usize programs i1
    let (b, out1) ← pool.add_openings o1 out
    ok (cont (iter1, out1, runs && b))

/-- [glaze_lasting_levers::pool::all_openings]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.all_openings_loop
  (iter : core.ops.range.Range Std.Usize)
  (programs : Slice (Option program.Program))
  (running : Slice (Array Std.Usize 2#usize))
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (runs : Bool) :
  Result (Bool × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  loop
    (fun (iter1, out1, runs1) => pool.all_openings_loop.body programs running
      iter1 out1 runs1)
    (iter, out, runs)

/-- [glaze_lasting_levers::pool::all_openings]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.all_openings
  (programs : Slice (Option program.Program))
  (running : Slice (Array Std.Usize 2#usize))
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (Bool × (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fp)))
  := do
  let i := Slice.len running
  pool.all_openings_loop { start := 0#usize, «end» := i } programs running out
    true

/-- [glaze_lasting_levers::pool::add_spare]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.add_spare
  (layout1 : layout.Layout) (session1 : session.Session) (now : Bool)
  (out : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  if now
  then
    let s ← session.Session.impl.slots session1
    let s1 ← session.Session.impl.products session1
    let s2 ← program.spare_sums layout1 s s1
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s2
    let s3 := alloc.vec.Vec.deref v
    moulin_core.secret.SecretVec.extend_from_slice
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes out s3
  else ok out

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Listed}::fill]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Listed.fill_loop0.body
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (d : glaze.draw.Draw) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    Std.U8 32#usize)) × glaze.draw.Draw) ((alloc.vec.Vec (Array Std.U8
    32#usize)) × glaze.draw.Draw))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, d))
  | some b =>
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        Std.U8 32#usize)) v b
    let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
    let (d1, s1) ← glaze.draw.Draw.fill d s
    let a1 := to_slice_mut_back s1
    let v1 := index_mut_back a1
    ok (cont (iter1, v1, d1))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Listed}::fill]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Listed.fill_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (d : glaze.draw.Draw) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × glaze.draw.Draw)
  := do
  loop
    (fun (iter1, v1, d1) => pool.Listed.fill_loop0.body iter1 v1 d1)
    (iter, v, d)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Listed}::fill]: loop body 1:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Listed.fill_loop1.body
  (shares : Slice moulin_core.field.Fp) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some k =>
    let f ← Slice.index_usize shares k
    let f1 ← pool.moved f
    let v1 ← alloc.vec.Vec.push v f1
    ok (cont (iter1, v1))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Listed}::fill]: loop 1:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Listed.fill_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (shares : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1) => pool.Listed.fill_loop1.body shares iter1 v1)
    (iter, v)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Listed}::fill]: loop body 2:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Listed.fill_loop2.body
  (shares : Slice moulin_core.field.Fp) (coins : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec (Array
    glaze_proof.field.Fp 4#usize))) (alloc.vec.Vec (Array glaze_proof.field.Fp
    4#usize)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done v)
  | some x =>
    let i ← coins + x
    let f ← Slice.index_usize shares i
    let f1 ← pool.moved f
    let i1 ← x / 4#usize
    let (a, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) v i1
    let i2 ← x % 4#usize
    let a1 ← Array.update a i2 f1
    let v1 := index_mut_back a1
    ok (cont (iter1, v1))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Listed}::fill]: loop 2:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Listed.fill_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (shares : Slice moulin_core.field.Fp) (coins : Std.Usize) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  loop
    (fun (iter1, v1) => pool.Listed.fill_loop2.body shares coins iter1 v1)
    (iter, v)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Listed}::fill]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Listed.fill
  (self : pool.Listed) (d : glaze.draw.Draw)
  (shares : Slice moulin_core.field.Fp) (coins : Std.Usize)
  (blocks : Std.Usize) :
  Result (pool.Listed × glaze.draw.Draw)
  := do
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut self.secret)
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let a := to_slice_mut_back s1
  let (v, d2) ←
    pool.Listed.fill_loop0 { start := 0#usize, «end» := blocks } self.seeds d1
  let v1 ← alloc.vec.Vec.reserve Global self.e coins
  let v2 ←
    pool.Listed.fill_loop1 { start := 0#usize, «end» := coins } v1 shares
  let i ← 4#usize * blocks
  let v3 ←
    pool.Listed.fill_loop2 { start := 0#usize, «end» := i } self.mu shares
      coins
  ok ({ self with e := v2, mu := v3, seeds := v, secret := a }, d2)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::start]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Run.start_loop.body
  (iter : core.ops.range.Range Std.Usize)
  (programs : alloc.vec.Vec (Option program.Program))
  (ready : alloc.vec.Vec (Option (program.Record × (Array Std.U8 64#usize)))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (Option program.Program)) × (alloc.vec.Vec (Option (program.Record × (Array
    Std.U8 64#usize))))) ((alloc.vec.Vec (Option program.Program)) ×
    (alloc.vec.Vec (Option (program.Record × (Array Std.U8 64#usize))))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (programs, ready))
  | some _ =>
    let programs1 ← alloc.vec.Vec.push programs none
    let ready1 ← alloc.vec.Vec.push ready none
    ok (cont (iter1, programs1, ready1))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::start]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Run.start_loop
  (iter : core.ops.range.Range Std.Usize)
  (programs : alloc.vec.Vec (Option program.Program))
  (ready : alloc.vec.Vec (Option (program.Record × (Array Std.U8 64#usize)))) :
  Result ((alloc.vec.Vec (Option program.Program)) × (alloc.vec.Vec (Option
    (program.Record × (Array Std.U8 64#usize)))))
  := do
  loop
    (fun (iter1, programs1, ready1) => pool.Run.start_loop.body iter1 programs1
      ready1)
    (iter, programs, ready)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::start]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.start
  (group : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (loaded : glaze_lasting_samples.store.Loaded) (request : pool.Request)
  (task : Slice Std.U8) (count : Std.U64) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (pool.Run × (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort)
  := do
  let r ← pool.tested group key loaded request task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (member, expected, load) := val
    let s ← lift (Array.to_slice fresh)
    let b ← glaze_joined.keys.blank s
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Bytes (¬ b)
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let parts ← pool.drawn key task count fresh
      let a ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          parts
      let a1 ← Array.index_usize a 0#usize
      let s1 ← lift (Array.to_slice a1)
      let a2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          parts
      let a3 ← Array.index_usize a2 1#usize
      let coins ← moulin_mpc.coins.Coins.new s1 a3
      let s2 := alloc.vec.Vec.deref request.set
      let pairs ← glaze_lasting.pairs.Pairs.new member s2
      let v ← pool.Request.fields request 0#usize
      let v1 ← moulin_mpc.coins.Coins.nonce coins expected
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let first ← moulin_mpc.channel.Round.new v ret
      let s3 := alloc.vec.Vec.deref request.set
      let keys ← glaze_lasting.pairs.Pairs.channel_keys member s3
      let a4 := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
      let v2 ←
        alloc.vec.from_elem (core.clone.CloneArray 4#usize
          glaze_proof.field.Fp.Insts.CoreCloneClone) a4 request.layout.blocks
      let a5 := Array.repeat 32#usize 0#u8
      let v3 ←
        alloc.vec.from_elem (core.clone.CloneArray 32#usize core.clone.CloneU8)
          a5 request.layout.blocks
      let v4 :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8)
          request.layout.blocks
      let a6 := Array.repeat 32#usize 0#u8
      let programs :=
        alloc.vec.Vec.with_capacity (Option program.Program)
          request.layout.blocks
      let ready :=
        alloc.vec.Vec.with_capacity (Option (program.Record × (Array Std.U8
          64#usize))) request.layout.blocks
      let (programs1, ready1) ←
        pool.Run.start_loop
          { start := 0#usize, «end» := request.layout.blocks } programs ready
      let r2 ← pool.Request.Insts.CoreCloneClone.clone request
      let c ←
        moulin_mpc.channel.Channel.party expected 0#usize pairs.place keys none
      let t ← moulin_mpc.toss.Tosses.new 1#u8 1#usize
      let a7 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          parts
      let a8 ← Array.index_usize a7 2#usize
      let a9 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          parts
      let a10 ← Array.index_usize a9 3#usize
      let z ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) (Array.make 2#usize [ a8, a10 ])
      let c1 ← chain.Chain.new request.layout request.ahead
      let a11 := Array.repeat 64#usize 0#u8
      let (o, c2) ← moulin_mpc.channel.Channel.send c first
      let r3 ← pool.due o
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok
          ({
             request := r2,
             load,
             place := pairs.place,
             channel := c2,
             coins,
             tosses := t,
             later := z,
             pairs := (some pairs),
             session := none,
             chain := c1,
             programs := programs1,
             tossed := a11,
             pieces := (alloc.vec.Vec.new Std.U8),
             round := 0#usize,
             listed :=
               {
                 e := (alloc.vec.Vec.new glaze_proof.field.Fp),
                 mu := v2,
                 seeds := v3,
                 leaves := v4,
                 list := (alloc.vec.Vec.new Std.U8),
                 secret := a6
               },
             toss := none,
             ready := ready1,
             spare := (alloc.vec.Vec.new moulin_core.field.Fp)
           }, val1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (pool.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (pool.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (pool.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      glaze_lasting.error.Abort) residual

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::sid]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.sid (self : pool.Run) : Result (Array Std.U8 64#usize) := do
  ok self.channel.sid

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::over]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.over (self : pool.Run) : Result Bool := do
  chain.Chain.over self.chain

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::of_block]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.of_block
  (self : pool.Run) (b : Std.Usize) :
  Result (core.result.Result (program.Record × (Array Std.U8 64#usize))
    glaze_lasting.error.Abort)
  := do
  let o ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option
      (program.Record × (Array Std.U8 64#usize)))) self.ready b
  match o with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State)
  | some p => ok (core.result.Result.Ok p)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::party]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.party (self : pool.Run) : Result Std.Usize := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.request.set self.place

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::blocks]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.blocks (self : pool.Run) : Result Std.Usize := do
  ok self.request.layout.blocks

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::send]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.send
  (self : pool.Run) (data : alloc.vec.Vec (alloc.vec.Vec Std.U8))
  (beside : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × pool.Run)
  := do
  let i ← self.round + 1#usize
  let v ← pool.Request.fields self.request i
  let r ← moulin_mpc.channel.Round.new v data
  let (o, c) ← moulin_mpc.channel.Channel.send self.channel r
  let r1 ← pool.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let val1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val beside
    ok (core.result.Result.Ok val1, { self with channel := c, round := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r2, { self with channel := c, round := i })

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::step]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.step
  (self : pool.Run) (b : Std.Usize) (round : Std.Usize)
  (sums : Slice moulin_core.field.Fp) :
  Result (Bool × pool.Run)
  := do
  let (o, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      program.Program)) self.programs b
  let (o1, o2) := core.option.Option.take o
  match o1 with
  | none => let v := index_mut_back o2
            ok (false, { self with programs := v })
  | some program1 =>
    let program2 ← program.Program.take program1 sums
    let i ← layout.Layout.rounds self.request.layout
    if round = i
    then
      let r ← program.Program.impl.record program2
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          (program.Record × (Array Std.U8 64#usize)))) self.ready b
      let v := index_mut_back o2
      let v1 := index_mut_back1 (some (r, self.channel.digest))
      ok (true, { self with programs := v, ready := v1 })
    else
      let v := index_mut_back o2
      let (_, index_mut_back1) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          program.Program)) v b
      let v1 := index_mut_back1 (some program2)
      ok (true, { self with programs := v1 })

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::step_all]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Run.step_all_loop.body
  (sums : Slice moulin_core.field.Fp)
  (running : alloc.vec.Vec (Array Std.Usize 2#usize))
  (iter : core.ops.range.Range Std.Usize) (self : pool.Run) («at» : Std.Usize)
  (runs : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Run × Std.Usize
    × Bool) (pool.Run × Std.Usize × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, «at», runs))
  | some i =>
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) running i
    let i1 ← Array.index_usize a 1#usize
    let count ← layout.Layout.openings self.request.layout i1
    let a1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) running i
    let i2 ← Array.index_usize a1 0#usize
    let a2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        Std.Usize 2#usize)) running i
    let i3 ← Array.index_usize a2 1#usize
    let i4 ← «at» + count
    let s ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        moulin_core.field.Fp) sums { start := «at», «end» := i4 }
    let (b, self1) ← pool.Run.step self i2 i3 s
    let at1 ← «at» + count
    ok (cont (iter1, self1, at1, runs && b))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::step_all]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Run.step_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Run)
  (sums : Slice moulin_core.field.Fp)
  (running : alloc.vec.Vec (Array Std.Usize 2#usize)) («at» : Std.Usize)
  (runs : Bool) :
  Result (pool.Run × Std.Usize × Bool)
  := do
  loop
    (fun (iter1, self1, at1, runs1) => pool.Run.step_all_loop.body sums running
      iter1 self1 at1 runs1)
    (iter, self, «at», runs)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::step_all]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.step_all
  (self : pool.Run) (sums : Slice moulin_core.field.Fp) (first : Std.Usize) :
  Result ((core.result.Result Std.Usize glaze_lasting.error.Abort) × pool.Run)
  := do
  let running ← chain.Chain.running self.chain
  let i := alloc.vec.Vec.len running
  let (self1, «at», runs) ←
    pool.Run.step_all_loop { start := 0#usize, «end» := i } self sums running
      first true
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State runs
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok «at», self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::begin]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.begin
  (self : pool.Run) (b : Std.Usize)
  (opened : alloc.vec.Vec moulin_core.field.Fp) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State, self)
  | some session1 =>
    let slots ← session.Session.impl.slots session1
    let products ← session.Session.impl.products session1
    let r ←
      program.Program.start self.request.layout self.request.far b slots
        products (self.place = 0#usize) opened
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (_, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
          program.Program)) self.programs b
      let v := index_mut_back (some val)
      ok (core.result.Result.Ok (), { self with programs := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r1, self)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::begin_all]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Run.begin_all_loop.body
  (sums : Slice moulin_core.field.Fp) (squared : alloc.vec.Vec Std.Usize)
  (count : Std.Usize) (iter : core.ops.range.Range Std.Usize) (self : pool.Run)
  (passed : core.result.Result Unit glaze_lasting.error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Run ×
    (core.result.Result Unit glaze_lasting.error.Abort)) (pool.Run ×
    (core.result.Result Unit glaze_lasting.error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, passed))
  | some i =>
    let b ← core.result.Result.is_ok passed
    if b
    then
      let i1 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          squared i
      let i2 ← count * i
      let i3 ← i + 1#usize
      let i4 ← count * i3
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice moulin_core.field.Fp)
          sums { start := i2, «end» := i4 }
      let v ←
        alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
      let (passed1, self1) ← pool.Run.begin self i1 v
      ok (cont (iter1, self1, passed1))
    else ok (cont (iter1, self, passed))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::begin_all]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Run.begin_all_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Run)
  (sums : Slice moulin_core.field.Fp) (squared : alloc.vec.Vec Std.Usize)
  (passed : core.result.Result Unit glaze_lasting.error.Abort)
  (count : Std.Usize) :
  Result (pool.Run × (core.result.Result Unit glaze_lasting.error.Abort))
  := do
  loop
    (fun (iter1, self1, passed1) => pool.Run.begin_all_loop.body sums squared
      count iter1 self1 passed1)
    (iter, self, passed)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::begin_all]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.begin_all
  (self : pool.Run) (sums : Slice moulin_core.field.Fp) :
  Result ((core.result.Result Std.Usize glaze_lasting.error.Abort) × pool.Run)
  := do
  let squared ← chain.Chain.squared self.chain
  let i ← layout.Layout.sources self.request.layout
  let count ← self.request.layout.per_block * i
  let i1 := alloc.vec.Vec.len squared
  let (self1, passed) ←
    pool.Run.begin_all_loop { start := 0#usize, «end» := i1 } self sums squared
      (core.result.Result.Ok ()) count
  let cf ← core.result.Result.Insts.CoreOpsTry.branch passed
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i2 := alloc.vec.Vec.len squared
    let i3 ← count * i2
    ok (core.result.Result.Ok i3, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r, self1)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::finish]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.finish
  (self : pool.Run) :
  Result ((core.result.Result pool.Next glaze_lasting.error.Abort) × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State, self)
  | some session1 =>
    let session2 ← session.Session.erase_products session1
    ok (core.result.Result.Ok pool.Next.Ready,
      { self with session := (some session2) })

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::values]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.values
  (self : pool.Run) :
  Result (core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
  := do
  match self.session with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State)
  | some session1 =>
    let squared ← chain.Chain.squared self.chain
    let running ← chain.Chain.running self.chain
    let i ← chain.Chain.values self.chain self.request.layout
    let v := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
    let out ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) v
    let s := alloc.vec.Vec.deref squared
    let out1 ←
      pool.all_squares self.request.layout session1 self.channel.digest s out
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out1
    let first := alloc.vec.Vec.len v1
    let s1 := alloc.vec.Vec.deref self.programs
    let s2 := alloc.vec.Vec.deref running
    let (b, out2) ← pool.all_openings s1 s2 out1
    let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b1 ← chain.Chain.spare self.chain
      let out3 ← pool.add_spare self.request.layout session1 b1 out2
      let (v2, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out3
      let (s3, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice
          moulin_core.field.Fp) v2 { start := first }
      let s4 ← moulin_mpc.pads.pad_openings self.channel s3
      let v3 := index_mut_back s4
      let out4 := deref_mut_back v3
      let v4 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) out4
      let s5 := alloc.vec.Vec.deref v4
      let v5 ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s5
      ok (core.result.Result.Ok v5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::advance]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.advance
  (self : pool.Run) (sums : Slice moulin_core.field.Fp) (word : Bool) :
  Result ((core.result.Result pool.Next glaze_lasting.error.Abort) × pool.Run)
  := do
  let (r, self1) ← pool.Run.begin_all self sums
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, self2) ← pool.Run.step_all self1 sums val
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let b ← chain.Chain.spare self2.chain
      let v ←
        if b
        then
          do
          let s ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice
              moulin_core.field.Fp) sums { start := val1 }
          alloc.slice.Slice.to_vec moulin_core.field.Fp.Insts.CoreCloneClone s
        else ok self2.spare
      let c ← chain.Chain.advance self2.chain word
      let b1 ← chain.Chain.over c
      if b1
      then pool.Run.finish { self2 with chain := c, spare := v }
      else
        let r2 ← pool.Run.values { self2 with chain := c, spare := v }
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s := alloc.vec.Vec.deref val2
          let (r3, self3) ←
            pool.Run.send { self2 with chain := c, spare := v }
              (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) s
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            ok (core.result.Result.Ok (pool.Next.Send val3), self3)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
                residual
            ok (r4, self3)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
              residual
          ok (r3, { self2 with chain := c, spare := v })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, self2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Next (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self1)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::carried]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.carried
  (self : pool.Run) (carries : Slice Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State, self)
  | some session1 =>
    let b ← chain.Chain.first self.chain
    if b
    then
      let (r, session2) ← session.Session.multiplied session1 carries
      ok (r, { self with session := (some session2) })
    else ok (core.result.Result.Ok (), self)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::chained]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.chained
  (self : pool.Run) (reply : Slice Std.U8) :
  Result ((core.result.Result pool.Next glaze_lasting.error.Abort) × pool.Run)
  := do
  let b := core.option.Option.is_some self.session
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.State b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← chain.Chain.values self.chain self.request.layout
    let form ← moulin_core.pack.Vector.values i
    let waits ← chain.Chain.waits self.chain
    let s ← lift (Array.to_slice (Array.make 1#usize [ form ]))
    let cut ← moulin_core.pack.len s
    let i1 ← lift (UScalar.cast_fromBool .Usize waits)
    let «end» ← cut + i1
    let b1 ← chain.Chain.first self.chain
    let more ←
      if b1
      then
        let i2 := alloc.vec.Vec.len self.request.set
        session.carries self.request.plan i2 self.place
      else ok 0#usize
    let i2 := Slice.len reply
    let i3 ← «end» + more
    let b2 : Bool ←
      if i2 = i3
      then
        do
        let s1 ← lift (Array.to_slice (Array.make 1#usize [ form ]))
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
            { «end» := cut }
        moulin_core.pack.fits s1 s2
      else ok false
    let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let word : Bool ←
        if waits
        then do
             let i4 ← Slice.index_usize reply cut
             ok (i4 = 1#u8)
        else ok false
      let (word1, b3) ←
        if waits
        then
          do
          let b4 : Bool ←
            if word
            then ok true
            else
              do
              let i4 ← Slice.index_usize reply cut
              if i4 = 0#u8
              then let b5 ← chain.Chain.empty self.chain
                   ok (¬ b5)
              else ok false
          ok (word, b4)
        else ok (word, true)
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Form b3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s1 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
            { «end» }
        let a ← chain.fold self.channel.digest s1
        let s2 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
            { start := «end» }
        let (r3, self1) ←
          pool.Run.carried
            { self with channel := { self.channel with digest := a } } s2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
              { «end» := cut }
          let sums ←
            moulin_core.pack.read_into
              moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s3
              (alloc.vec.Vec.new moulin_core.field.Fp)
          let s4 := alloc.vec.Vec.deref sums
          pool.Run.advance self1 s4 word1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
              residual
          ok (r4, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
            residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Next (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::early]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.early
  (self : pool.Run) (loaded : glaze_lasting_samples.store.Loaded)
  (landed : moulin_mpc.channel.Landed) («at» : Std.Usize) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State, self)
  | some session1 =>
    let (r, session2) ← session.Session.projected session1 landed «at»
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r1, session3) ←
        session.Session.impl.early session2 loaded self.tossed
          self.channel.digest
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
        pool.Run.send { self with session := (some session3) } val s
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r2, { self with session := (some session3) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r1, { self with session := (some session2) })

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::total]: loop body 1:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Run.total_loop0_loop0.body
  (piece : alloc.vec.Vec Std.U8) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 64#usize) (carry : Std.U32) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × Std.U32) (Array Std.U8 64#usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sum)
  | some i =>
    let i1 ← Array.index_usize sum i
    let i2 ← lift (UScalar.cast .U32 i1)
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) piece
        i
    let i4 ← lift (UScalar.cast .U32 i3)
    let i5 ← i2 + i4
    let carry1 ← carry + i5
    let i6 ← lift (UScalar.cast .U8 carry1)
    let a ← Array.update sum i i6
    let carry2 ← carry1 >>> 8#i32
    ok (cont (iter1, a, carry2))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::total]: loop 1:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Run.total_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U8 64#usize)
  (piece : alloc.vec.Vec Std.U8) (carry : Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, sum1, carry1) => pool.Run.total_loop0_loop0.body piece iter1
      sum1 carry1)
    (iter, sum, carry)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::total]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Run.total_loop0.body
  (v : alloc.vec.Vec Std.Usize) (c : moulin_mpc.channel.Channel)
  (v1 : alloc.vec.Vec Std.U8) (l : pool.Listed)
  (landed : moulin_mpc.channel.Landed) (size : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U8 64#usize)
  (secrets : alloc.vec.Vec Std.U8) (opens : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × (alloc.vec.Vec Std.U8) × Bool) ((Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, secrets, opens))
  | some l1 =>
    let i ← pool.PIECE * l1
    let i1 ← l1 + 1#usize
    let i2 ← pool.PIECE * i1
    let listed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        v1 { start := i, «end» := i2 }
    let entry ← moulin_mpc.channel.Landed.entry landed 0#usize l1
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) entry
        { «end» := 64#usize }
    let (piece, holds) ←
      moulin_mpc.commitment.open c l1 (moulin_mpc.labels.Echo.Toss 1#u8) listed
        s 64#usize
    let sum1 ←
      pool.Run.total_loop0_loop0 { start := 0#usize, «end» := 64#usize } sum
        piece 0#u32
    let i3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        l1
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
        { start := 64#usize }
    let due ← glaze_lasting.strings.toss_commit c.sid i3 s1
    let s2 ← lift (Array.to_slice due)
    let i4 ← l1 + 1#usize
    let i5 ← size * i4
    let i6 ← i5 - 64#usize
    let i7 ← l1 + 1#usize
    let i8 ← size * i7
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        l.list { start := i6, «end» := i8 }
    let b ← moulin_mpc.channel.same s2 s3
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
        { start := 64#usize }
    let secrets1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 secrets s4
    ok (cont (iter1, sum1, secrets1, opens && (holds && b)))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::total]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Run.total_loop0
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (c : moulin_mpc.channel.Channel) (v1 : alloc.vec.Vec Std.U8)
  (l : pool.Listed) (landed : moulin_mpc.channel.Landed) (size : Std.Usize)
  (sum : Array Std.U8 64#usize) (secrets : alloc.vec.Vec Std.U8) (opens : Bool)
  :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, sum1, secrets1, opens1) => pool.Run.total_loop0.body v c v1 l
      landed size iter1 sum1 secrets1 opens1)
    (iter, sum, secrets, opens)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::total]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.total
  (self : pool.Run) (landed : moulin_mpc.channel.Landed) :
  Result (core.result.Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort)
  := do
  let size ← pool.Request.entry self.request
  let sum := Array.repeat 64#usize 0#u8
  let i := alloc.vec.Vec.len self.request.set
  let (sum1, secrets, opens) ←
    pool.Run.total_loop0 { start := 0#usize, «end» := i } self.request.set
      self.channel self.pieces self.listed landed size sum (alloc.vec.Vec.new
      Std.U8) true
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Opening opens
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok (sum1, secrets))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      glaze_lasting.error.Abort) residual

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::toss]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.impl.toss
  (self : pool.Run) (loaded : glaze_lasting_samples.store.Loaded)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × pool.Run)
  := do
  let r ← pool.Run.total self landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (sum, secrets) := val
    let c ← moulin_mpc.toss.Coin.on self.channel.sid 1#u16 sum
    let s ← moulin_mpc.toss.Coin.stream c 0#usize 0#usize
    let (a, _) ← moulin_core.hash.Stream.bytes 64#usize s
    let s1 ← lift (Array.to_slice self.request.name)
    let s2 := alloc.vec.Vec.deref secrets
    let a1 ← glaze_lasting.strings.toss_seed self.request.key s1 before s2
    let b ← class.Class.hashed self.request.plan.class
    if b
    then
      pool.Run.early { self with tossed := a, toss := (some a1) } loaded landed
        1#usize
    else
      match self.session with
      | none =>
        ok (core.result.Result.Err glaze_lasting.error.Abort.State,
          { self with tossed := a, toss := (some a1) })
      | some session1 =>
        let (r1, session2) ← session.Session.project session1 a
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let s3 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          pool.Run.send
            {
              self
                with
                session := (some session2), tossed := a, toss := (some a1)
            } val1 s3
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
          ok (r2,
            {
              self
                with
                session := (some session2), tossed := a, toss := (some a1)
            })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::hashed]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.hashed
  (self : pool.Run) :
  Result ((core.result.Result (alloc.vec.Vec (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort) × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State, self)
  | some session1 =>
    let b ← class.Class.hashed self.request.plan.class
    if b
    then
      let (r, session2) ← session.Session.project session1 self.channel.digest
      ok (r, { self with session := (some session2) })
    else
      ok (core.result.Result.Ok (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)),
        self)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::uploaded]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.uploaded
  (self : pool.Run) (loaded : glaze_lasting_samples.store.Loaded)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed)
  (beside : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × pool.Run)
  := do
  let size := alloc.vec.Vec.len self.request.set
  let cut ← session.summed self.request.plan size
  let i ← session.quotients self.request.plan size self.place
  let «end» ← cut + i
  let i1 := Slice.len beside
  let r ←
    glaze_lasting.error.check glaze_lasting.error.Abort.Form («end» <= i1)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) beside
        { «end» := cut }
    let a ← chain.fold self.channel.digest s
    match self.session with
    | none =>
      ok (core.result.Result.Err glaze_lasting.error.Abort.State,
        { self with channel := { self.channel with digest := a } })
    | some session1 =>
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) beside
          { «end» := cut }
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) beside
          { start := cut, «end» }
      let s3 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) beside
          { start := «end» }
      let (r1, session2) ←
        session.Session.uploaded session1 loaded before landed 2#usize s1 s2 s3
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, self1) ←
          pool.Run.hashed
            {
              self
                with
                channel := { self.channel with digest := a },
                session := (some session2)
            }
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let s4 ← moulin_mpc.channel.Landed.impl.common landed 0#usize
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s4
          let s5 ← moulin_mpc.channel.Landed.impl.common landed 1#usize
          let v1 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
          let entry ← moulin_mpc.toss.Tosses.opening self1.tosses 1#u8
          let s6 ← lift (Array.to_slice self1.listed.secret)
          let entry1 ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s6
          let a1 ←
            Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes) self1.listed.secret
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ entry1 ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let (ret1, _) ← alloc.vec.Vec.append Global ret val
          let s7 ← lift (Array.to_slice (Std.Array.empty Std.U8))
          pool.Run.send
            {
              self1
                with
                pieces := v,
                listed := { self1.listed with list := v1, secret := a1 }
            } ret1 s7
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
          ok (r3, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r2,
          {
            self
              with
              channel := { self.channel with digest := a },
              session := (some session2)
          })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::places]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.places
  (self : pool.Run) (loaded : glaze_lasting_samples.store.Loaded)
  (prover : Std.Usize) (block : Std.Usize) :
  Result glaze_lasting_samples.relation.Places
  := do
  let a ← pool.Run.sid self
  let f ← glaze_lasting_samples.store.Loaded.form loaded
  let i ← glaze_lasting_samples.params.Form.impl.own f
  ok { setup := loaded.store.sid, run := a, prover, block, rank := i }

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::leaves]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Run.leaves_loop.body
  (l : pool.Listed) (block : glaze_lasting_samples.relation.Block)
  (b : Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (pre : alloc.vec.Vec glaze_lasting.relation.Pre) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.relation.Pre)) (pool.Listed ×
    glaze_lasting_samples.relation.Block × (alloc.vec.Vec
    glaze_lasting.relation.Pre)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (l, block, pre))
  | some k =>
    let s ← lift (Array.to_slice block.context)
    let fixed ← glaze_lasting.strings.fixed s block.seed k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) l.e k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) l.mu b
    let p ← glaze_lasting.strings.pre fixed f a
    let pre1 ← alloc.vec.Vec.push pre p
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes) fixed.direction
    ok (cont (iter1, pre1))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::leaves]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Run.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (l : pool.Listed)
  (block : glaze_lasting_samples.relation.Block) (b : Std.Usize)
  (pre : alloc.vec.Vec glaze_lasting.relation.Pre) :
  Result (pool.Listed × glaze_lasting_samples.relation.Block × (alloc.vec.Vec
    glaze_lasting.relation.Pre))
  := do
  loop
    (fun (iter1, pre1) => pool.Run.leaves_loop.body l block b iter1 pre1)
    (iter, pre)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::leaves]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.leaves
  (self : pool.Run) (loaded : glaze_lasting_samples.store.Loaded)
  (block : glaze_lasting_samples.relation.Block) (b : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let pre :=
    alloc.vec.Vec.with_capacity glaze_lasting.relation.Pre
      self.request.layout.per_block
  let i ← b * self.request.layout.per_block
  let i1 ← b + 1#usize
  let i2 ← i1 * self.request.layout.per_block
  let (l, block1, pre1) ←
    pool.Run.leaves_loop { start := i, «end» := i2 } self.listed block b pre
  let i3 ← pool.Run.party { self with listed := l }
  let places ← pool.Run.places { self with listed := l } loaded i3 b
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      I32.Insts.ZeroizeDefaultIsZeroes) loaded.store.own
  let s := alloc.vec.Vec.deref v
  let i4 ← b * self.request.layout.per_block
  let i5 ← lift (UScalar.cast .U64 i4)
  let s1 := alloc.vec.Vec.deref pre1
  glaze_lasting_samples.relation.leaves places s block1 i5 s1

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::block]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.block
  (self : pool.Run) (key : glaze_joined.keys.Key) (b : Std.Usize) :
  Result glaze_lasting_samples.relation.Block
  := do
  let a ← pool.Run.sid self
  let i ← pool.Run.party self
  let i1 ← lift (UScalar.cast .U32 b)
  let context ← glaze_joined.toss.context a i i1
  let a1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
      32#usize)) self.listed.seeds b
  let a2 ← glaze_joined.keys.Key.kappa key
  ok { context, seed := a1, kappa := a2 }

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::node]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.node
  (self : pool.Run) (key : glaze_joined.keys.Key)
  (loaded : glaze_lasting_samples.store.Loaded) (b : Std.Usize) :
  Result ((Array Std.U8 48#usize) × pool.Run)
  := do
  let block ← pool.Run.block self key b
  let leaves ← pool.Run.leaves self loaded block b
  let s ← lift (Array.to_slice block.context)
  let s1 := alloc.vec.Vec.deref leaves
  let (root, _) ← glaze_lasting.strings.root_and_path s s1 0#usize
  let s2 := alloc.vec.Vec.deref leaves
  let v ← glaze_lasting.strings.packed s2
  let v1 ← alloc.vec.Vec.push self.listed.leaves v
  let s3 ← lift (Array.to_slice block.context)
  let a ← pool.node s3 root
  ok (a, { self with listed := { self.listed with leaves := v1 } })

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::list]: loop body 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_levers.pool.Run.list_loop.body
  (key : glaze_joined.keys.Key) (loaded : glaze_lasting_samples.store.Loaded)
  (iter : core.ops.range.Range Std.Usize) (self : pool.Run)
  (entry : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Run ×
    (alloc.vec.Vec Std.U8)) (pool.Run × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, entry))
  | some b =>
    let (a, self1) ← pool.Run.node self key loaded b
    let s ← lift (Array.to_slice a)
    let entry1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s
    ok (cont (iter1, self1, entry1))

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::list]: loop 0:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting_levers.pool.Run.list_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Run)
  (key : glaze_joined.keys.Key) (loaded : glaze_lasting_samples.store.Loaded)
  (entry : alloc.vec.Vec Std.U8) :
  Result (pool.Run × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, entry1) => pool.Run.list_loop.body key loaded iter1
      self1 entry1)
    (iter, self, entry)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::list]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.list
  (self : pool.Run) (key : glaze_joined.keys.Key)
  (loaded : glaze_lasting_samples.store.Loaded) :
  Result ((alloc.vec.Vec Std.U8) × pool.Run)
  := do
  let i ← pool.Request.entry self.request
  let entry := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← pool.Run.blocks self
  let (self1, entry1) ←
    pool.Run.list_loop { start := 0#usize, «end» := i1 } self key loaded entry
  let a ← pool.Run.sid self1
  let i2 ← pool.Run.party self1
  let s ← lift (Array.to_slice self1.listed.secret)
  let a1 ← glaze_lasting.strings.toss_commit a i2 s
  let s1 ← lift (Array.to_slice a1)
  let entry2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry1 s1
  ok (entry2, self1)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::upload]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.upload
  (self : pool.Run) (key : glaze_joined.keys.Key)
  (loaded : glaze_lasting_samples.store.Loaded) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × pool.Run)
  := do
  let party ← pool.Run.party self
  let c ← moulin_mpc.coins.Coins.derive self.coins self.channel.sid
  let (r, t) ← moulin_mpc.toss.Tosses.draw self.tosses self.channel c
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let c1 ← moulin_mpc.coins.Coins.erase c moulin_mpc.coins.Key.Early
    let a ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
        64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
        self.later
    let a1 ← Array.index_usize a 1#usize
    let draws ← glaze_lasting.draws.Draws.new a1 self.channel.sid
    let (o, o1) := core.option.Option.take self.pairs
    let r1 ← pool.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let p ← session.Plan.Insts.CoreCloneClone.clone self.request.plan
      let r2 ←
        session.Session.upload loaded val1 p self.channel.sid
          self.channel.digest draws
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (session1, masks, beside, frames) := val2
        let a2 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
            64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.later
        let a3 ← Array.index_usize a2 0#usize
        let s ← lift (Array.to_slice a3)
        let s1 ← lift (Array.to_slice self.channel.sid)
        let i ← lift (UScalar.cast .U16 party)
        let a4 ← lift (core.num.U16.to_le_bytes i)
        let s2 ← lift (Array.to_slice a4)
        let s3 ← lift (Array.to_slice (Array.make 3#usize [ s, s1, s2 ]))
        let d ← glaze.draw.Draw.new (Rust.toStr "glaze-samples/list") s3
        let z ←
          zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize
            (Array.Insts.ZeroizeZeroize 2#usize (Array.Insts.ZeroizeZeroize
            64#usize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes))) self.later
        let shares ←
          pool.padded self.request.layout self.request.layout.blocks session1
            self.channel.sid
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
        let s4 := alloc.vec.Vec.deref v
        let i1 ← layout.Layout.coins self.request.layout
        let (l, _) ←
          pool.Listed.fill self.listed d s4 i1 self.request.layout.blocks
        let s5 := alloc.vec.Vec.deref frames
        let beside1 ←
          alloc.vec.Vec.extend_from_slice core.clone.CloneU8 beside s5
        let (v1, self1) ←
          pool.Run.list
            {
              self
                with
                coins := c1,
                tosses := t,
                later := z,
                pairs := o1,
                session := (some session1),
                listed := l
            } key loaded
        let y ←
          lift (Std.Array.to_slice (Array.make 3#usize [ val, v1, masks ] :
            Array (alloc.vec.Vec Std.U8) 3#usize))
        let ret := alloc.slice.Slice.into_vec y
        let s6 := alloc.vec.Vec.deref beside1
        pool.Run.send self1 ret s6
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, { self with coins := c1, tosses := t, pairs := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, { self with coins := c1, tosses := t, pairs := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8)
        glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with coins := c, tosses := t })

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::test]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.test
  (self : pool.Run) (loaded : glaze_lasting_samples.store.Loaded)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result pool.Next glaze_lasting.error.Abort) × pool.Run ×
    glaze_lasting_samples.store.Loaded)
  := do
  match self.session with
  | none =>
    ok (core.result.Result.Err glaze_lasting.error.Abort.State, self, loaded)
  | some session1 =>
    let (r, session2, loaded1) ←
      session.Session.test_early session1 loaded before landed 0#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      ok (core.result.Result.Ok (pool.Next.Write val),
        { self with session := (some session2) }, loaded1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r1, { self with session := (some session2) }, loaded1)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::take]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.take
  (self : pool.Run) (key : glaze_joined.keys.Key)
  (loaded : glaze_lasting_samples.store.Loaded)
  (last : Option (Array Std.U8 64#usize)) (reply : Slice Std.U8) :
  Result ((core.result.Result pool.Next glaze_lasting.error.Abort) × pool.Run ×
    glaze_lasting_samples.store.Loaded)
  := do
  let stage ← pool.Request.stage self.request self.round
  let fields ← pool.Request.fields self.request self.round
  let s := alloc.vec.Vec.deref fields
  let v ← moulin_mpc.wire.common_to s self.channel.parties self.place
  let s1 := alloc.vec.Vec.deref v
  let i ← moulin_core.pack.len s1
  let s2 := alloc.vec.Vec.deref fields
  let v1 ← moulin_mpc.wire.private_to s2 self.channel.parties self.place
  let s3 := alloc.vec.Vec.deref v1
  let i1 ← moulin_core.pack.len s3
  let cut ← i + i1
  let b ← pool.Stage.Insts.CoreCmpPartialEqStage.eq stage pool.Stage.Upload
  let beside : Bool ←
    if b
    then ok true
    else pool.Stage.Insts.CoreCmpPartialEqStage.eq stage pool.Stage.Chain
  let i2 := Slice.len reply
  let b1 : Bool ←
    if cut = i2
    then ok true
    else if beside
         then let i3 := Slice.len reply
              ok (cut < i3)
         else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Form b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s4 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
        { «end» := cut }
    let (r1, c) ← moulin_mpc.channel.Channel.receive self.channel s4
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (c1, b2) ←
        if self.round > 0#usize
        then ok (c, true)
        else
          do
          let b3 ←
            core.cmp.PartialEq.ne.trait_default
              (core.option.Option.Insts.CoreCmpPartialEqOption
              (Array.Insts.CoreCmpPartialEqArray 64#usize
              core.cmp.PartialEqU8)) last (some c.sid)
          ok (c, b3)
      let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.State b2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        match stage with
        | pool.Stage.Nonces =>
          let (r3, self1) ←
            pool.Run.upload { self with channel := c1 } key loaded
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (pool.Next.Send val1), self1, loaded)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
                residual
            ok (r4, self1, loaded)
        | pool.Stage.Upload =>
          let s5 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
              { start := cut }
          let (r3, self1) ←
            pool.Run.uploaded { self with channel := c1 } loaded
              self.channel.digest val s5
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (pool.Next.Send val1), self1, loaded)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
                residual
            ok (r4, self1, loaded)
        | pool.Stage.Toss =>
          let (r3, self1) ←
            pool.Run.impl.toss { self with channel := c1 } loaded
              self.channel.digest val
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (pool.Next.Send val1), self1, loaded)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
                residual
            ok (r4, self1, loaded)
        | pool.Stage.Project =>
          let (r3, self1) ←
            pool.Run.early { self with channel := c1 } loaded val 0#usize
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (pool.Next.Send val1), self1, loaded)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
                residual
            ok (r4, self1, loaded)
        | pool.Stage.Early =>
          pool.Run.test { self with channel := c1 } loaded self.channel.digest
            val
        | pool.Stage.Chain =>
          let (r3, self1) ← pool.Run.chained { self with channel := c1 } reply
          ok (r3, self1, loaded)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pool.Next (core.convert.FromSame glaze_lasting.error.Abort)
            residual
        ok (r3, { self with channel := c1 }, loaded)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next glaze_lasting.error.Abort.Insts.CoreConvertFromAbort
          residual
      ok (r2, { self with channel := c }, loaded)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Next (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self, loaded)

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::multiply]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.multiply
  (self : pool.Run) (loaded : glaze_lasting_samples.store.Loaded) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err glaze_lasting.error.Abort.State, self)
  | some session1 =>
    let (r, session2) ← session.Session.multiply session1 loaded
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let r1 ← pool.Run.values { self with session := (some session2) }
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let s := alloc.vec.Vec.deref val1
        let val2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val s
        let s1 := alloc.vec.Vec.deref val2
        pool.Run.send { self with session := (some session2) }
          (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) s1
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r2, { self with session := (some session2) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r1, { self with session := (some session2) })

/-- [glaze_lasting_levers::pool::{glaze_lasting_levers::pool::Run}::kept]:
    Source: 'glaze/lasting-levers/src/pool.rs' -/
def _root_.glaze_lasting_levers.pool.Run.kept
  (self : pool.Run) (l : Std.Usize) (b : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i ← pool.Request.entry self.request
  let i1 ← i * l
  let i2 ← glaze_lasting.strings.SHORT * b
  let «at» ← i1 + i2
  let i3 ← «at» + glaze_lasting.strings.SHORT
  alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
    self.listed.list { start := «at», «end» := i3 }

end glaze_lasting_levers
