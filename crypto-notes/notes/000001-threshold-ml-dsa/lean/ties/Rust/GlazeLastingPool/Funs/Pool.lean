-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingPool.Types
import Rust.GlazeLasting.Models
import Rust.GlazeLastingPool.Funs.CoreSrcArrayEquality
import Rust.GlazeLastingPool.Funs.CoreSrcOption
import Rust.Std.Extra.VecAppend
import Rust.Std.Extra.ZeroizingZeroize
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::pool::echo]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.echo
  (toss : Std.U8) (bytes : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  let v ← moulin_core.pack.Vector.bytes bytes
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let f ←
    moulin_mpc.wire.Field.new (moulin_mpc.wire.Route.Echo
      (moulin_mpc.labels.Echo.Toss toss)) s
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
      moulin_mpc.wire.Field 1#usize))
  ok (alloc.slice.Slice.into_vec y)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::entry]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.entry (self : pool.Request) : Result Std.Usize := do
  let i ← strings.SHORT * self.layout.blocks
  i + 64#usize

/-- [glaze_lasting::pool::MULTIPLY]
    Source: 'glaze/lasting/src/pool.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.pool.MULTIPLY : Std.Usize := 6#usize

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::fields]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.fields
  (self : pool.Request) (round : Std.Usize) :
  Result (alloc.vec.Vec moulin_mpc.wire.Field)
  := do
  let i ← pool.Request.entry self
  let v ← moulin_core.pack.Vector.bytes i
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  let listed ← moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s
  let size := alloc.vec.Vec.len self.set
  match round.val with
  | 0 => moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
  | 1 =>
    let f ← moulin_mpc.rounds.commitments 2#usize
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ f, listed ] : Array
        moulin_mpc.wire.Field 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let v1 ← session.fields session.Step.Upload self.plan size
    let (ret1, _) ← alloc.vec.Vec.append Global ret v1
    ok ret1
  | 2 => let i1 ← 64#usize + strings.SECRET
         pool.echo 1#u8 i1
  | 3 =>
    let out ←
      if self.tossed
      then
        do
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ listed ] : Array
            moulin_mpc.wire.Field 1#usize))
        ok (alloc.slice.Slice.into_vec y)
      else ok (alloc.vec.Vec.new moulin_mpc.wire.Field)
    let v1 ← session.fields session.Step.Project self.plan size
    let (out1, _) ← alloc.vec.Vec.append Global out v1
    ok out1
  | 4 =>
    let i1 ← if self.tossed
             then 64#usize + strings.SECRET
             else ok 64#usize
    pool.echo 2#u8 i1
  | 5 => session.fields session.Step.Early self.plan size
  | 6 => session.fields session.Step.Multiply self.plan size
  | _ =>
    let i1 ← round - pool.MULTIPLY
    let i2 ← i1 - 1#usize
    let i3 ← layout.Layout.openings self.layout i2
    let f ← moulin_mpc.wire.Field.values i3
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    ok (alloc.slice.Slice.into_vec y)

/-- [glaze_lasting::pool::DESIGN]
    Source: 'glaze/lasting/src/pool.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.pool.DESIGN : Array Std.U8 8#usize :=
  Array.make 8#usize [
    103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 108#u8, 112#u8
    ]

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::task]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Request.task_loop0.body
  (counts : Array Std.Usize 7#usize) (iter : core.ops.range.Range Std.Usize)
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

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::task]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Request.task_loop0
  (iter : core.ops.range.Range Std.Usize) (counts : Array Std.Usize 7#usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => pool.Request.task_loop0.body counts iter1 bytes1)
    (iter, bytes)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::task]: loop body 1:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Request.task_loop1.body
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

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::task]: loop 1:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Request.task_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (signers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, signers1) => pool.Request.task_loop1.body v iter1 signers1)
    (iter, signers)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::task]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.task (self : pool.Request) : Result moulin_mpc.task.Task := do
  let i ← lift (UScalar.cast_fromBool .Usize self.layout.tree)
  let bytes := alloc.vec.Vec.with_capacity Std.U8 28#usize
  let «name» := Array.repeat 64#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 7#usize [
        self.layout.blocks, self.layout.per_block, self.layout.groups,
        self.layout.chain, self.layout.index, i, self.plan.lanes
        ]))
  let i1 := Slice.len s
  let bytes1 ←
    pool.Request.task_loop0 { start := 0#usize, «end» := i1 }
      (Array.make 7#usize [
        self.layout.blocks, self.layout.per_block, self.layout.groups,
        self.layout.chain, self.layout.index, i, self.plan.lanes
        ]) bytes
  let s1 := alloc.vec.Vec.deref bytes1
  let a ← lift (core.num.U64.to_le_bytes self.far)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice self.name)
  let s4 ← lift (Array.to_slice self.store)
  let a1 ← params.Form.bytes self.form
  let s5 ← lift (Array.to_slice a1)
  let s6 ← lift (Array.to_slice (Array.make 5#usize [ s1, s2, s3, s4, s5 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/pool-task") s6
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

/-- [glaze_lasting::pool::{impl core::clone::Clone for glaze_lasting::pool::Request}::clone]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.Insts.CoreCloneClone.clone
  (self : pool.Request) : Result pool.Request := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.set
  let l ← layout.Layout.Insts.CoreCloneClone.clone self.layout
  let p ← session.Plan.Insts.CoreCloneClone.clone self.plan
  let b ← lift (core.clone.impls.CloneBool.clone self.tossed)
  let i ← lift (core.clone.impls.CloneU64.clone self.far)
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.key
  let a1 ← core.array.CloneArray.clone core.clone.CloneU8 self.name
  let a2 ← core.array.CloneArray.clone core.clone.CloneU8 self.store
  let f ← params.Form.Insts.CoreCloneClone.clone self.form
  ok
    {
      set := v,
      layout := l,
      plan := p,
      tossed := b,
      far := i,
      key := a,
      «name» := a1,
      store := a2,
      form := f
    }

/-- [glaze_lasting::pool::moved]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.moved (x : moulin_core.field.Fp) : Result glaze_proof.field.Fp := do
  let i ← moulin_core.field.Fp.value x
  glaze_proof.field.Fp.new i

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::rounds]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.rounds (self : pool.Request) : Result Std.Usize := do
  let i ← layout.Layout.rounds self.layout
  let i1 ← pool.MULTIPLY + i
  i1 + 2#usize

/-- [glaze_lasting::pool::START]
    Source: 'glaze/lasting/src/pool.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.pool.START : Std.U8 := 16#u8

/-- [glaze_lasting::pool::PIECE]
    Source: 'glaze/lasting/src/pool.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.pool.PIECE : Std.Usize := 128#usize

/-- Trait implementation: [glaze_lasting::pool::{impl core::clone::Clone for glaze_lasting::pool::Request}]
    Source: 'glaze/lasting/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting.pool.Request.Insts.CoreCloneClone : core.clone.Clone pool.Request := {
  clone := pool.Request.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::new]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Request.new_loop.body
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

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::new]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Request.new_loop
  (iter : core.ops.range.Range Std.Usize) (set : Slice Std.Usize)
  (i : Std.Usize) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => pool.Request.new_loop.body set i iter1 fits1)
    (iter, fits)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::new]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.new
  (group : glaze_joined.keys.Group) (store1 : Array Std.U8 64#usize)
  (form : params.Form) (set : Slice Std.Usize) (blocks : Std.Usize)
  (groups : Std.Usize) (tree : Bool) :
  Result (core.result.Result pool.Request error.Abort)
  := do
  let gp ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp1 ←
    glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let b ← glaze_joined.form.Form.bare gp1.row.form
  let (row, kind, fits) ←
    if b
    then
      do
      let (r, b1) ←
        if gp1.row.form.level = 192#u8
        then let i := Slice.len set
             ok (gp.row.core, decide (i = gp.row.core.signers))
        else ok (gp.row.core, false)
      ok (r, gp1.row.form, b1)
    else ok (gp.row.core, gp1.row.form, false)
  let b1 : Bool ←
    if 2#usize <= row.t
    then
      let i := Slice.len set
      if row.t <= i
      then let i1 := Slice.len set
           ok (i1 <= params.MOST_PARTIES)
      else ok false
    else ok false
  let i := Slice.len set
  let fits1 ←
    pool.Request.new_loop { start := 0#usize, «end» := i } set row.n (fits &&
      b1)
  let r ← error.check error.Abort.Task fits1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let gp2 ←
      glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
    let layout1 ←
      layout.Layout.new row.per_block blocks groups row.chain gp2.row.comb tree
    let r1 ← core.option.Option.ok_or layout1 error.Abort.Task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let tossed ← glaze_joined.form.Form.tossed kind
      let i1 ← if tossed
               then ok 3#usize
               else ok 5#usize
      let plan ← layout.Layout.plan val i1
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
          tossed,
          far := gp5.follows.far,
          key := gp3.digest,
          «name» := gp4.name,
          store := store1,
          form
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Request (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pool.Request (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::set]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.impl.set
  (self : pool.Request) : Result (Slice Std.Usize) := do
  ok (alloc.vec.Vec.deref self.set)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::counts]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.counts
  (self : pool.Request) : Result (Array Std.Usize 2#usize) := do
  ok (Array.make 2#usize [ self.layout.blocks, self.layout.groups ])

/-- [glaze_lasting::pool::{glaze_lasting::pool::Request}::seeded]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Request.seeded (self : pool.Request) : Result Std.Usize := do
  if self.tossed
  then ok 4#usize
  else ok 2#usize

/-- [glaze_lasting::pool::{impl core::ops::drop::Drop for glaze_lasting::pool::Listed}::drop]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Listed.Insts.CoreOpsDropDrop.drop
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
  let v3 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.caps
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) self.secrets
  ok { self with e := v, mu := v1, seeds := v2, caps := v3, secrets := a }

/-- Trait implementation: [glaze_lasting::pool::{impl core::ops::drop::Drop for glaze_lasting::pool::Listed}]
    Source: 'glaze/lasting/src/pool.rs' -/
@[reducible]
def _root_.glaze_lasting.pool.Listed.Insts.CoreOpsDropDrop : core.ops.drop.Drop pool.Listed := {
  drop := pool.Listed.Insts.CoreOpsDropDrop.drop
}

/-- [glaze_lasting::pool::due]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.due
  {T : Type} (x : Option T) : Result (core.result.Result T error.Abort) := do
  core.option.Option.ok_or x error.Abort.State

/-- [glaze_lasting::pool::names]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.names
  (group : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (loaded : store.Loaded) (request : pool.Request) :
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
  let a ← store.Loaded.name loaded
  let b1 ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a request.store
  let stored : Bool ←
    if b1
    then
      do
      let f ← store.Loaded.form loaded
      params.Form.Insts.CoreCmpPartialEqForm.eq f request.form
    else ok false
  if ours
  then
    if stored
    then
      let kp1 ← glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let b2 ← glaze_joined.form.Form.tossed kp1.form
      ok (request.tossed = b2)
    else ok false
  else ok false

/-- [glaze_lasting::pool::tested]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.tested
  (group : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (loaded : store.Loaded) (request : pool.Request) (task : Slice Std.U8) :
  Result (core.result.Result (member.Member × moulin_mpc.task.Task × ext.Load)
    error.Abort)
  := do
  let r ← member.Member.of group key
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let expected ← pool.Request.task request
    let load ← store.Loaded.load_name loaded
    let v ← moulin_mpc.task.Task.write expected
    let s := alloc.vec.Vec.deref v
    let b ← moulin_mpc.channel.same s task
    let r1 ← error.check error.Abort.Task b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let b1 ← pool.names group key loaded request
      let r2 ← error.check error.Abort.Task b1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let b2 ← store.Loaded.serves loaded val
        let r3 ← error.check error.Abort.Task b2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s1 := alloc.vec.Vec.deref request.set
          let r4 ← store.Loaded.admits loaded load s1
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let a ← glaze_joined.keys.Key.kappa key
            let z ←
              zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 128#usize
                (zeroize.Zeroize.Blanket I32.Insts.ZeroizeDefaultIsZeroes)) a
            let a1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (Array.Insts.ZeroizeZeroize 128#usize (zeroize.Zeroize.Blanket
                I32.Insts.ZeroizeDefaultIsZeroes)) z
            let b3 ← relation.in_range a1
            let r5 ← error.check error.Abort.Task b3
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              ok (core.result.Result.Ok (val, expected, load))
            | core.ops.control_flow.ControlFlow.Break residual =>
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (member.Member × moulin_mpc.task.Task × ext.Load)
                (core.convert.FromSame error.Abort) residual
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (member.Member × moulin_mpc.task.Task × ext.Load)
              (core.convert.FromSame error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (member.Member × moulin_mpc.task.Task × ext.Load)
            (core.convert.FromSame error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (member.Member × moulin_mpc.task.Task × ext.Load)
          (core.convert.FromSame error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (member.Member × moulin_mpc.task.Task × ext.Load)
        (core.convert.FromSame error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (member.Member × moulin_mpc.task.Task × ext.Load) (core.convert.FromSame
      error.Abort) residual

/-- [glaze_lasting::pool::drawn]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.drawn_loop.body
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

/-- [glaze_lasting::pool::drawn]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.drawn_loop
  (iter : core.ops.range.Range Std.Usize) (d : glaze.draw.Draw)
  (parts : zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize)) :
  Result (zeroize.Zeroizing (Array (Array Std.U8 64#usize) 4#usize))
  := do
  loop
    (fun (iter1, d1, parts1) => pool.drawn_loop.body iter1 d1 parts1)
    (iter, d, parts)

/-- [glaze_lasting::pool::drawn]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.drawn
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
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/pool-coins") s4
  let a3 := Array.repeat 64#usize 0#u8
  let a4 := Array.repeat 4#usize a3
  let parts ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 4#usize
      (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes))) a4
  pool.drawn_loop { start := 0#usize, «end» := 4#usize } d parts

/-- [glaze_lasting::pool::shape]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.shape (tossed : Bool) : Result glaze_joined.form.Params := do
  if tossed
  then ok relation.TOSSED
  else ok relation.PLAIN

/-- [glaze_lasting::pool::padded]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.padded_loop0.body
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

/-- [glaze_lasting::pool::padded]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.padded_loop0
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (session1 : session.Session)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => pool.padded_loop0.body layout1 session1 iter1
      shares1)
    (iter, shares)

/-- [glaze_lasting::pool::padded]: loop body 1:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.padded_loop1.body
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

/-- [glaze_lasting::pool::padded]: loop 1:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.padded_loop1
  (iter : core.ops.range.Range Std.Usize) (layout1 : layout.Layout)
  (session1 : session.Session)
  (shares : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, shares1) => pool.padded_loop1.body layout1 session1 iter1
      shares1)
    (iter, shares)

/-- [glaze_lasting::pool::padded]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.padded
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
    pairs.Pairs.add_zero_p session1.pairs (Rust.toStr "glaze-lasting/coin-pad") s1
      s2
  let v2 := deref_mut_back1 s3
  ok (deref_mut_back v2)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Listed}::fill]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Listed.fill_loop0.body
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

/-- [glaze_lasting::pool::{glaze_lasting::pool::Listed}::fill]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Listed.fill_loop0
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array Std.U8 32#usize)) (d : glaze.draw.Draw) :
  Result ((alloc.vec.Vec (Array Std.U8 32#usize)) × glaze.draw.Draw)
  := do
  loop
    (fun (iter1, v1, d1) => pool.Listed.fill_loop0.body iter1 v1 d1)
    (iter, v, d)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Listed}::fill]: loop body 1:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Listed.fill_loop1.body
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

/-- [glaze_lasting::pool::{glaze_lasting::pool::Listed}::fill]: loop 1:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Listed.fill_loop1
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_proof.field.Fp)
  (shares : Slice moulin_core.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, v1) => pool.Listed.fill_loop1.body shares iter1 v1)
    (iter, v)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Listed}::fill]: loop body 2:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Listed.fill_loop2.body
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

/-- [glaze_lasting::pool::{glaze_lasting::pool::Listed}::fill]: loop 2:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Listed.fill_loop2
  (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  (shares : Slice moulin_core.field.Fp) (coins : Std.Usize) :
  Result (alloc.vec.Vec (Array glaze_proof.field.Fp 4#usize))
  := do
  loop
    (fun (iter1, v1) => pool.Listed.fill_loop2.body shares coins iter1 v1)
    (iter, v)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Listed}::fill]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Listed.fill
  (self : pool.Listed) (d : glaze.draw.Draw)
  (shares : Slice moulin_core.field.Fp) (coins : Std.Usize)
  (blocks : Std.Usize) :
  Result (pool.Listed × glaze.draw.Draw)
  := do
  let (a, index_mut_back) ← Array.index_mut_usize self.secrets 0#usize
  let (s, to_slice_mut_back) ← lift (Array.to_slice_mut a)
  let (d1, s1) ← glaze.draw.Draw.fill d s
  let a1 := to_slice_mut_back s1
  let a2 := index_mut_back a1
  let (a3, index_mut_back1) ← Array.index_mut_usize a2 1#usize
  let (s2, to_slice_mut_back1) ← lift (Array.to_slice_mut a3)
  let (d2, s3) ← glaze.draw.Draw.fill d1 s2
  let a4 := to_slice_mut_back1 s3
  let (v, d3) ←
    pool.Listed.fill_loop0 { start := 0#usize, «end» := blocks } self.seeds d2
  let v1 ← alloc.vec.Vec.reserve Global self.e coins
  let v2 ←
    pool.Listed.fill_loop1 { start := 0#usize, «end» := coins } v1 shares
  let i ← 4#usize * blocks
  let v3 ←
    pool.Listed.fill_loop2 { start := 0#usize, «end» := i } self.mu shares
      coins
  let a5 := index_mut_back1 a4
  ok ({ self with e := v2, mu := v3, seeds := v, secrets := a5 }, d3)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::start]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.start
  (group : glaze_joined.keys.Group) (key : glaze_joined.keys.Key)
  (loaded : store.Loaded) (request : pool.Request) (task : Slice Std.U8)
  (count : Std.U64) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result (pool.Run × (alloc.vec.Vec Std.U8)) error.Abort)
  := do
  let r ← pool.tested group key loaded request task
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (member1, expected, load) := val
    let s ← lift (Array.to_slice fresh)
    let b ← glaze_joined.keys.blank s
    let r1 ← error.check error.Abort.Bytes (¬ b)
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
      let pairs1 ← pairs.Pairs.new member1 s2
      let v ← pool.Request.fields request 0#usize
      let v1 ← moulin_mpc.coins.Coins.nonce coins expected
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let first ← moulin_mpc.channel.Round.new v ret
      let s3 := alloc.vec.Vec.deref request.set
      let keys ← pairs.Pairs.channel_keys member1 s3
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
      let v5 :=
        alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8)
          request.layout.blocks
      let a6 := Array.repeat 64#usize 0#u8
      let a7 := Array.repeat 32#usize 0#u8
      let a8 := Array.repeat 2#usize a7
      let r2 ← pool.Request.Insts.CoreCloneClone.clone request
      let c ←
        moulin_mpc.channel.Channel.party expected 0#usize pairs1.place keys
          none
      let t ← moulin_mpc.toss.Tosses.new 1#u8 2#usize
      let a9 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          parts
      let a10 ← Array.index_usize a9 2#usize
      let a11 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (Array.Insts.ZeroizeZeroize 4#usize (Array.Insts.ZeroizeZeroize
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)))
          parts
      let a12 ← Array.index_usize a11 3#usize
      let z ←
        zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 2#usize
          (Array.Insts.ZeroizeZeroize 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes))) (Array.make 2#usize [ a10, a12 ])
      let (o, c1) ← moulin_mpc.channel.Channel.send c first
      let r3 ← pool.due o
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        ok (core.result.Result.Ok
          ({
             request := r2,
             load,
             place := pairs1.place,
             channel := c1,
             coins,
             tosses := t,
             later := z,
             pairs := (some pairs1),
             session := none,
             program := none,
             pieces := (alloc.vec.Vec.new Std.U8),
             round := 0#usize,
             listed :=
               {
                 e := (alloc.vec.Vec.new glaze_proof.field.Fp),
                 mu := v2,
                 seeds := v3,
                 caps := v4,
                 leaves := v5,
                 list := (alloc.vec.Vec.new Std.U8),
                 roots := (alloc.vec.Vec.new Std.U8),
                 early := a6,
                 halves := (alloc.vec.Vec.new Std.U8),
                 secrets := a8
               },
             toss := none,
             record := none
           }, val1))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (pool.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (pool.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame error.Abort)
        residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (pool.Run × (alloc.vec.Vec Std.U8)) (core.convert.FromSame error.Abort)
      residual

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::sid]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.sid (self : pool.Run) : Result (Array Std.U8 64#usize) := do
  ok self.channel.sid

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::last]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.last (self : pool.Run) : Result (Array Std.U8 64#usize) := do
  ok self.channel.digest

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::party]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.party (self : pool.Run) : Result Std.Usize := do
  alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
    self.request.set self.place

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::blocks]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.blocks (self : pool.Run) : Result Std.Usize := do
  ok self.request.layout.blocks

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::size]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.size (self : pool.Run) : Result Std.Usize := do
  pool.Request.entry self.request

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::send]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.send
  (self : pool.Run) (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  let i ← self.round + 1#usize
  let v ← pool.Request.fields self.request i
  let round ← moulin_mpc.channel.Round.new v data
  let (o, c) ← moulin_mpc.channel.Channel.send self.channel round
  let r ← pool.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok (pool.Next.Send val),
      { self with channel := c, round := i })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Next (core.convert.FromSame error.Abort) residual
    ok (r1, { self with channel := c, round := i })

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::open]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.open
  (self : pool.Run) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  match self.program with
  | none => ok (core.result.Result.Err error.Abort.State, self)
  | some program1 =>
    let (o, program2) ← program.Program.next program1
    match o with
    | none =>
      let (o1, o2) := core.option.Option.take (some program2)
      let r ← pool.due o1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let r1 ← program.Program.impl.record val
        ok (core.result.Result.Ok pool.Next.Ready,
          { self with program := o2, record := (some r1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pool.Next (core.convert.FromSame error.Abort) residual
        ok (r1, { self with program := o2 })
    | some shares =>
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let s1 ← moulin_mpc.pads.pad_openings self.channel s
      let v1 := deref_mut_back1 s1
      let shares1 := deref_mut_back v1
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) shares1
      let s2 := alloc.vec.Vec.deref v2
      let v3 ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s2
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ v3 ] : Array
          (alloc.vec.Vec Std.U8) 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      pool.Run.send { self with program := (some program2) } ret

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::multiplied]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.multiplied
  (self : pool.Run) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err error.Abort.State, self)
  | some session1 =>
    let (r, session2) ← session.Session.multiplied session1 landed 0#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let slots ← session.Session.impl.slots session2
      let squares ← session.Session.impl.squares session2
      let r1 ←
        program.Program.start self.request.layout self.request.far slots
          squares (self.place = 0#usize) val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        pool.Run.open
          { self with session := (some session2), program := (some val1) }
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pool.Next (core.convert.FromSame error.Abort) residual
        ok (r2, { self with session := (some session2) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame error.Abort) residual
      ok (r1, { self with session := (some session2) })

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::opens]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Run.opens_loop.body
  (entries : Slice Std.U8) (secrets : Slice Std.U8) (early : Bool)
  (size : Std.Usize) (sid : Array Std.U8 64#usize)
  (set : alloc.vec.Vec Std.Usize) (iter : core.ops.range.Range Std.Usize)
  (opens : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opens)
  | some l =>
    let party ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) set
        l
    let i ← strings.SECRET * l
    let i1 ← l + 1#usize
    let i2 ← strings.SECRET * i1
    let secret ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) secrets { start := i, «end» := i2 }
    let due ←
      if early
      then glaze_joined.tossed.early_commit sid party secret
      else strings.toss_commit sid party secret
    let s ← lift (Array.to_slice due)
    let i3 ← l + 1#usize
    let i4 ← size * i3
    let i5 ← i4 - 64#usize
    let i6 ← l + 1#usize
    let i7 ← size * i6
    let s1 ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) entries { start := i5, «end» := i7 }
    let b ← moulin_mpc.channel.same s s1
    ok (cont (iter1, opens && b))

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::opens]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Run.opens_loop
  (iter : core.ops.range.Range Std.Usize) (entries : Slice Std.U8)
  (secrets : Slice Std.U8) (early : Bool) (size : Std.Usize)
  (sid : Array Std.U8 64#usize) (set : alloc.vec.Vec Std.Usize) (opens : Bool)
  :
  Result Bool
  := do
  loop
    (fun (iter1, opens1) => pool.Run.opens_loop.body entries secrets early size
      sid set iter1 opens1)
    (iter, opens)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::opens]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.opens
  (self : pool.Run) (entries : Slice Std.U8) (secrets : Slice Std.U8)
  (early : Bool) :
  Result (core.result.Result Unit error.Abort)
  := do
  let size ← pool.Run.size self
  let sid ← pool.Run.sid self
  let i := alloc.vec.Vec.len self.request.set
  let opens ←
    pool.Run.opens_loop { start := 0#usize, «end» := i } entries secrets early
      size sid self.request.set true
  error.check error.Abort.Opening opens

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::seed]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.seed
  (self : pool.Run) (before : Array Std.U8 64#usize) (secrets : Slice Std.U8) :
  Result ((core.result.Result Unit error.Abort) × pool.Run)
  := do
  let s := alloc.vec.Vec.deref self.listed.list
  let r ← pool.Run.opens self s secrets false
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s1 ← lift (Array.to_slice self.request.name)
    let a ← strings.toss_seed self.request.key s1 before secrets
    ok (core.result.Result.Ok (), { self with toss := (some a) })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::second_seed]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.second_seed
  (self : pool.Run) (before : Array Std.U8 64#usize)
  (secrets : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit error.Abort) × pool.Run)
  := do
  if self.request.tossed
  then let s := alloc.vec.Vec.deref secrets
       pool.Run.seed self before s
  else ok (core.result.Result.Ok (), self)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::total]: loop body 1:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Run.total_loop0_loop0.body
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

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::total]: loop 1:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Run.total_loop0_loop0
  (iter : core.ops.range.Range Std.Usize) (sum : Array Std.U8 64#usize)
  (piece : alloc.vec.Vec Std.U8) (carry : Std.U32) :
  Result (Array Std.U8 64#usize)
  := do
  loop
    (fun (iter1, sum1, carry1) => pool.Run.total_loop0_loop0.body piece iter1
      sum1 carry1)
    (iter, sum, carry)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::total]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Run.total_loop0.body
  (c : moulin_mpc.channel.Channel) (v : alloc.vec.Vec Std.U8) (number : Std.U8)
  (landed : moulin_mpc.channel.Landed) (iter : core.ops.range.Range Std.Usize)
  (sum : Array Std.U8 64#usize) (secrets : alloc.vec.Vec Std.U8) (opens : Bool)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Array Std.U8
    64#usize) × (alloc.vec.Vec Std.U8) × Bool) ((Array Std.U8 64#usize) ×
    (alloc.vec.Vec Std.U8) × Bool))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (sum, secrets, opens))
  | some l =>
    let i ← 2#usize * l
    let i1 ← lift (UScalar.cast .Usize number)
    let i2 ← i + i1
    let i3 ← i2 - 1#usize
    let «at» ← pool.PIECE * i3
    let entry ← moulin_mpc.channel.Landed.entry landed 0#usize l
    let i4 ← «at» + pool.PIECE
    let listed ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) v
        { start := «at», «end» := i4 }
    let s ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) entry
        { «end» := 64#usize }
    let (piece, holds) ←
      moulin_mpc.commitment.open c l (moulin_mpc.labels.Echo.Toss number)
        listed s 64#usize
    let sum1 ←
      pool.Run.total_loop0_loop0 { start := 0#usize, «end» := 64#usize } sum
        piece 0#u32
    let s1 ←
      core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) entry
        { start := 64#usize }
    let secrets1 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 secrets s1
    ok (cont (iter1, sum1, secrets1, opens && holds))

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::total]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Run.total_loop0
  (iter : core.ops.range.Range Std.Usize) (c : moulin_mpc.channel.Channel)
  (v : alloc.vec.Vec Std.U8) (number : Std.U8)
  (landed : moulin_mpc.channel.Landed) (sum : Array Std.U8 64#usize)
  (secrets : alloc.vec.Vec Std.U8) (opens : Bool) :
  Result ((Array Std.U8 64#usize) × (alloc.vec.Vec Std.U8) × Bool)
  := do
  loop
    (fun (iter1, sum1, secrets1, opens1) => pool.Run.total_loop0.body c v
      number landed iter1 sum1 secrets1 opens1)
    (iter, sum, secrets, opens)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::total]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.total
  (self : pool.Run) (number : Std.U8) (landed : moulin_mpc.channel.Landed) :
  Result (core.result.Result (moulin_mpc.toss.Coin × (alloc.vec.Vec Std.U8))
    error.Abort)
  := do
  let sum := Array.repeat 64#usize 0#u8
  let i := alloc.vec.Vec.len self.request.set
  let (sum1, secrets, opens) ←
    pool.Run.total_loop0 { start := 0#usize, «end» := i } self.channel
      self.pieces number landed sum (alloc.vec.Vec.new Std.U8) true
  let r ← error.check error.Abort.Opening opens
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i1 ← lift (UScalar.cast .U16 number)
    let c ← moulin_mpc.toss.Coin.on self.channel.sid i1 sum1
    ok (core.result.Result.Ok (c, secrets))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (moulin_mpc.toss.Coin × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      error.Abort) residual

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::early]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.early
  (self : pool.Run) (loaded : store.Loaded) (before : Array Std.U8 64#usize)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  let r ← pool.Run.total self 2#u8 landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (coin, secrets) := val
    let (r1, self1) ← pool.Run.second_seed self before secrets
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match self1.session with
      | none => ok (core.result.Result.Err error.Abort.State, self1)
      | some session1 =>
        let (r2, session2) ←
          session.Session.impl.early session1 loaded coin self1.channel.digest
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          pool.Run.send { self1 with session := (some session2) } val1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              pool.Next (core.convert.FromSame error.Abort) residual
          ok (r3, { self1 with session := (some session2) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Next (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::opening]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.opening
  (self : pool.Run) (toss : Std.U8) (secret : Option Std.Usize) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  let entry ← moulin_mpc.toss.Tosses.opening self.tosses toss
  let (l, entry1) ←
    match secret with
    | none => ok (self.listed, entry)
    | some i =>
      do
      let a ← Array.index_usize self.listed.secrets i
      let s ← lift (Array.to_slice a)
      let entry2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s
      let (a1, index_mut_back) ← Array.index_mut_usize self.listed.secrets i
      let a2 ←
        Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes) a1
      let a3 := index_mut_back a2
      ok ({ self.listed with secrets := a3 }, entry2)
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ entry1 ] : Array
      (alloc.vec.Vec Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  pool.Run.send { self with listed := l } ret

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::projected]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.projected
  (self : pool.Run) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err error.Abort.State, self)
  | some session1 =>
    let i ← lift (UScalar.cast_fromBool .Usize self.request.tossed)
    let (r, session2) ← session.Session.projected session1 landed i
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (b, l, tossed) ←
        if self.request.tossed
        then
          do
          let s ← moulin_mpc.channel.Landed.impl.common landed 0#usize
          let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
          ok (true, { self.listed with list := v }, true)
        else ok (false, self.listed, false)
      if tossed
      then
        pool.Run.opening
          {
            self
              with
              request := { self.request with tossed := b },
              session := (some session2),
              listed := l
          } 2#u8 (some 0#usize)
      else
        pool.Run.opening
          {
            self
              with
              request := { self.request with tossed := b },
              session := (some session2),
              listed := l
          } 2#u8 none
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame error.Abort) residual
      ok (r1, { self with session := (some session2) })

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::first_seed]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.first_seed
  (self : pool.Run) (before : Array Std.U8 64#usize)
  (secrets : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit error.Abort) × pool.Run)
  := do
  if self.request.tossed
  then
    let s := alloc.vec.Vec.deref self.listed.roots
    let s1 := alloc.vec.Vec.deref secrets
    let r ← pool.Run.opens self s s1 true
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 ← lift (Array.to_slice self.request.name)
      let s3 := alloc.vec.Vec.deref secrets
      let a ← glaze_joined.tossed.early self.request.key s2 before s3
      ok (core.result.Result.Ok (),
        { self with listed := { self.listed with early := a } })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit (core.convert.FromSame error.Abort) residual
      ok (r1, self)
  else let s := alloc.vec.Vec.deref secrets
       pool.Run.seed self before s

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::leaves]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Run.leaves_loop.body
  (l : pool.Listed) (block : relation.Block) (b : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (pre : alloc.vec.Vec relation.Pre) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    relation.Pre)) (relation.Block × (alloc.vec.Vec relation.Pre)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (block, pre))
  | some k =>
    let s ← lift (Array.to_slice block.context)
    let fixed ← strings.fixed s block.seed k
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) l.e k
    let a ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
        glaze_proof.field.Fp 4#usize)) l.mu b
    let p ← strings.pre fixed f a
    let pre1 ← alloc.vec.Vec.push pre p
    let _ ←
      alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        I128.Insts.ZeroizeDefaultIsZeroes) fixed.direction
    ok (cont (iter1, pre1))

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::leaves]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Run.leaves_loop
  (iter : core.ops.range.Range Std.Usize) (l : pool.Listed)
  (block : relation.Block) (b : Std.Usize) (pre : alloc.vec.Vec relation.Pre) :
  Result (relation.Block × (alloc.vec.Vec relation.Pre))
  := do
  loop
    (fun (iter1, pre1) => pool.Run.leaves_loop.body l block b iter1 pre1)
    (iter, pre)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::leaves]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.leaves
  (self : pool.Run) (block : relation.Block) (b : Std.Usize) :
  Result (alloc.vec.Vec (Array Std.U8 64#usize))
  := do
  let pre :=
    alloc.vec.Vec.with_capacity relation.Pre self.request.layout.per_block
  let i ← b * self.request.layout.per_block
  let i1 ← b + 1#usize
  let i2 ← i1 * self.request.layout.per_block
  let (block1, pre1) ←
    pool.Run.leaves_loop { start := i, «end» := i2 } self.listed block b pre
  let p ← pool.shape self.request.tossed
  let i3 ← b * self.request.layout.per_block
  let i4 ← lift (UScalar.cast .U64 i3)
  let s := alloc.vec.Vec.deref pre1
  relation.leaves p block1 i4 s

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::block]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.block
  (self : pool.Run) (key : glaze_joined.keys.Key) (b : Std.Usize) :
  Result relation.Block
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

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::node]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.node
  (self : pool.Run) (key : glaze_joined.keys.Key) (b : Std.Usize) :
  Result ((Array Std.U8 64#usize) × pool.Run)
  := do
  let block ← pool.Run.block self key b
  let leaves ← pool.Run.leaves self block b
  let s ← lift (Array.to_slice block.context)
  let s1 := alloc.vec.Vec.deref leaves
  let («over», _) ← strings.root_and_path s s1 0#usize
  let s2 := alloc.vec.Vec.deref leaves
  let v ← strings.packed s2
  let v1 ← alloc.vec.Vec.push self.listed.leaves v
  if self.request.tossed
  then
    let i ←
      pool.Run.size { self with listed := { self.listed with leaves := v1 } }
    let i1 ← i * self.place
    let i2 ← strings.SHORT * b
    let «at» ← i1 + i2
    let i3 ← «at» + strings.SHORT
    let s3 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
        self.listed.roots { start := «at», «end» := i3 }
    let v2 ← strings.shorts s3
    let root ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.U8
        64#usize)) v2 0#usize
    let s4 ← lift (Array.to_slice block.context)
    let gamma ← relation.tossed.coefficients self.listed.early s4
    let s5 ← lift (Array.to_slice block.context)
    let s6 := alloc.vec.Vec.deref gamma
    let a ← relation.tossed.digest block root s6
    let half ← glaze_joined.tossed.half s5 a «over»
    let s7 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) half
        { «end» := strings.SHORT }
    let v3 ←
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 self.listed.halves s7
    let s8 ← lift (Array.to_slice block.context)
    let s9 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) half
        { «end» := strings.SHORT }
    let s10 ← lift (Array.to_slice block.context)
    let z ← glaze_joined.tossed.call_secret s10 block.seed
    let a1 ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
        (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) z
    let s11 ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a1 ()
    let a2 ← glaze_joined.tossed.node s8 s9 s11
    ok (a2,
      { self with listed := { self.listed with leaves := v1, halves := v3 } })
  else
    let (digest, cap) ← relation.commit block
    let v2 ← alloc.vec.Vec.push self.listed.caps cap
    let s3 ← lift (Array.to_slice block.context)
    let a ← strings.node s3 digest «over»
    ok (a,
      { self with listed := { self.listed with caps := v2, leaves := v1 } })

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::list]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Run.list_loop.body
  (key : glaze_joined.keys.Key) (iter : core.ops.range.Range Std.Usize)
  (self : pool.Run) (entry : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Run ×
    (alloc.vec.Vec Std.U8)) (pool.Run × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, entry))
  | some b =>
    let (a, self1) ← pool.Run.node self key b
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := strings.SHORT }
    let entry1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s
    ok (cont (iter1, self1, entry1))

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::list]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Run.list_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Run)
  (key : glaze_joined.keys.Key) (entry : alloc.vec.Vec Std.U8) :
  Result (pool.Run × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, entry1) => pool.Run.list_loop.body key iter1 self1
      entry1)
    (iter, self, entry)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::list]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.list
  (self : pool.Run) (key : glaze_joined.keys.Key) :
  Result ((alloc.vec.Vec Std.U8) × pool.Run)
  := do
  let i ← pool.Run.size self
  let entry := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← pool.Run.blocks self
  let (self1, entry1) ←
    pool.Run.list_loop { start := 0#usize, «end» := i1 } self key entry
  let a ← pool.Run.sid self1
  let i2 ← pool.Run.party self1
  let a1 ← Array.index_usize self1.listed.secrets 0#usize
  let s ← lift (Array.to_slice a1)
  let a2 ← strings.toss_commit a i2 s
  let s1 ← lift (Array.to_slice a2)
  let entry2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry1 s1
  ok (entry2, self1)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::project]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.project
  (self : pool.Run) (key : glaze_joined.keys.Key)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  let r ← pool.Run.total self 1#u8 landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (coin, secrets) := val
    let (r1, self1) ← pool.Run.first_seed self before secrets
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match self1.session with
      | none => ok (core.result.Result.Err error.Abort.State, self1)
      | some session1 =>
        let (r2, session2) ← session.Session.project session1 coin
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let (self2, all) ←
            if self1.request.tossed
            then
              do
              let (v, self3) ←
                pool.Run.list { self1 with session := (some session2) } key
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
                  (alloc.vec.Vec Std.U8) 1#usize))
              let ret := alloc.slice.Slice.into_vec y
              ok (self3, ret)
            else
              ok ({ self1 with session := (some session2) }, alloc.vec.Vec.new
                (alloc.vec.Vec Std.U8))
          let (all1, _) ← alloc.vec.Vec.append Global all val1
          pool.Run.send self2 all1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              pool.Next (core.convert.FromSame error.Abort) residual
          ok (r3, { self1 with session := (some session2) })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame error.Abort) residual
      ok (r2, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Next (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::uploaded]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.uploaded
  (self : pool.Run) (loaded : store.Loaded) (before : Array Std.U8 64#usize)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err error.Abort.State, self)
  | some session1 =>
    let (r, session2) ←
      session.Session.uploaded session1 loaded before landed 2#usize
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s ← moulin_mpc.channel.Landed.impl.common landed 0#usize
      let v ← alloc.slice.Slice.to_vec core.clone.CloneU8 s
      let (b, v1, v2) ←
        if self.request.tossed
        then
          do
          let s1 ← moulin_mpc.channel.Landed.impl.common landed 1#usize
          let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          ok (true, self.listed.list, v3)
        else
          do
          let s1 ← moulin_mpc.channel.Landed.impl.common landed 1#usize
          let v3 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s1
          ok (false, v3, self.listed.roots)
      let i ← lift (UScalar.cast_fromBool .Usize b)
      pool.Run.opening
        {
          self
            with
            request := { self.request with tossed := b },
            session := (some session2),
            pieces := v,
            listed := { self.listed with list := v1, roots := v2 }
        } 1#u8 (some i)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame error.Abort) residual
      ok (r1, { self with session := (some session2) })

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::root]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.root
  (self : pool.Run) (key : glaze_joined.keys.Key) (b : Std.Usize) :
  Result ((Array Std.U8 64#usize) × pool.Run)
  := do
  let b1 ← pool.Run.block self key b
  let (root, cap) ← relation.tossed.root b1
  let v ← alloc.vec.Vec.push self.listed.caps cap
  ok (root, { self with listed := { self.listed with caps := v } })

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::roots]: loop body 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.pool.Run.roots_loop.body
  (key : glaze_joined.keys.Key) (iter : core.ops.range.Range Std.Usize)
  (self : pool.Run) (entry : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × pool.Run ×
    (alloc.vec.Vec Std.U8)) (pool.Run × (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, entry))
  | some b =>
    let (a, self1) ← pool.Run.root self key b
    let s ←
      core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a
        { «end» := strings.SHORT }
    let entry1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry s
    ok (cont (iter1, self1, entry1))

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::roots]: loop 0:
    Source: 'glaze/lasting/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_lasting.pool.Run.roots_loop
  (iter : core.ops.range.Range Std.Usize) (self : pool.Run)
  (key : glaze_joined.keys.Key) (entry : alloc.vec.Vec Std.U8) :
  Result (pool.Run × (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, self1, entry1) => pool.Run.roots_loop.body key iter1 self1
      entry1)
    (iter, self, entry)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::roots]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.roots
  (self : pool.Run) (key : glaze_joined.keys.Key) :
  Result ((alloc.vec.Vec Std.U8) × pool.Run)
  := do
  let i ← pool.Run.size self
  let entry := alloc.vec.Vec.with_capacity Std.U8 i
  let i1 ← pool.Run.blocks self
  let (self1, entry1) ←
    pool.Run.roots_loop { start := 0#usize, «end» := i1 } self key entry
  let a ← pool.Run.sid self1
  let i2 ← pool.Run.party self1
  let a1 ← Array.index_usize self1.listed.secrets 1#usize
  let s ← lift (Array.to_slice a1)
  let a2 ← glaze_joined.tossed.early_commit a i2 s
  let s1 ← lift (Array.to_slice a2)
  let entry2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 entry1 s1
  ok (entry2, self1)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::upload]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.upload
  (self : pool.Run) (key : glaze_joined.keys.Key) (loaded : store.Loaded) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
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
    let draws1 ← draws.Draws.new a1 self.channel.sid
    let (o, o1) := core.option.Option.take self.pairs
    let r1 ← pool.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let p ← session.Plan.Insts.CoreCloneClone.clone self.request.plan
      let r2 ←
        session.Session.upload loaded val1 p self.channel.sid
          self.channel.digest draws1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let (session1, data) := val2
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
        let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/list") s3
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
        let (self1, entry) ←
          if self.request.tossed
          then
            do
            let (entry1, self2) ←
              pool.Run.roots
                {
                  self
                    with
                    coins := c1,
                    tosses := t,
                    later := z,
                    pairs := o1,
                    session := (some session1),
                    listed := l
                } key
            ok (self2, entry1)
          else
            do
            let (entry1, self2) ←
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
                } key
            ok (self2, entry1)
        let y ←
          lift (Std.Array.to_slice (Array.make 2#usize [ val, entry ] : Array
            (alloc.vec.Vec Std.U8) 2#usize))
        let ret := alloc.slice.Slice.into_vec y
        let (ret1, _) ← alloc.vec.Vec.append Global ret data
        pool.Run.send self1 ret1
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pool.Next (core.convert.FromSame error.Abort) residual
        ok (r3, { self with coins := c1, tosses := t, pairs := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame error.Abort) residual
      ok (r2, { self with coins := c1, tosses := t, pairs := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Next error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with coins := c, tosses := t })

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::opened]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.opened
  (self : pool.Run) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run)
  := do
  match self.program with
  | none => ok (core.result.Result.Err error.Abort.State, self)
  | some program1 =>
    let v ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let s := alloc.vec.Vec.deref v
    let program2 ← program.Program.take program1 s
    pool.Run.open { self with program := (some program2) }

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::test]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.test
  (self : pool.Run) (loaded : store.Loaded) (before : Array Std.U8 64#usize)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run × store.Loaded)
  := do
  match self.session with
  | none => ok (core.result.Result.Err error.Abort.State, self, loaded)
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
          pool.Next (core.convert.FromSame error.Abort) residual
      ok (r1, { self with session := (some session2) }, loaded1)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::take]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.take
  (self : pool.Run) (key : glaze_joined.keys.Key) (loaded : store.Loaded)
  (last : Option (Array Std.U8 64#usize)) (reply : Slice Std.U8) :
  Result ((core.result.Result pool.Next error.Abort) × pool.Run × store.Loaded)
  := do
  let (r, c) ← moulin_mpc.channel.Channel.receive self.channel reply
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (c1, b) ←
      if self.round > 0#usize
      then ok (c, true)
      else
        do
        let b1 ←
          core.cmp.PartialEq.ne.trait_default
            (core.option.Option.Insts.CoreCmpPartialEqOption
            (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8))
            last (some c.sid)
        ok (c, b1)
    let r1 ← error.check error.Abort.State b
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      match self.round.val with
      | 0 =>
        let (r2, self1) ←
          pool.Run.upload { self with channel := c1 } key loaded
        ok (r2, self1, loaded)
      | 1 =>
        let (r2, self1) ←
          pool.Run.uploaded { self with channel := c1 } loaded
            self.channel.digest val
        ok (r2, self1, loaded)
      | 2 =>
        let (r2, self1) ←
          pool.Run.project { self with channel := c1 } key self.channel.digest
            val
        ok (r2, self1, loaded)
      | 3 =>
        let (r2, self1) ← pool.Run.projected { self with channel := c1 } val
        ok (r2, self1, loaded)
      | 4 =>
        let (r2, self1) ←
          pool.Run.early { self with channel := c1 } loaded self.channel.digest
            val
        ok (r2, self1, loaded)
      | 5 =>
        pool.Run.test { self with channel := c1 } loaded self.channel.digest
          val
      | 6 =>
        let (r2, self1) ← pool.Run.multiplied { self with channel := c1 } val
        ok (r2, self1, loaded)
      | _ =>
        let (r2, self1) ← pool.Run.opened { self with channel := c1 } val
        ok (r2, self1, loaded)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Next (core.convert.FromSame error.Abort) residual
      ok (r2, { self with channel := c1 }, loaded)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Next error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with channel := c }, loaded)

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::multiply]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.multiply
  (self : pool.Run) (loaded : store.Loaded) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × pool.Run)
  := do
  match self.session with
  | none => ok (core.result.Result.Err error.Abort.State, self)
  | some session1 =>
    let (r, session2) ← session.Session.multiply session1 loaded
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (r1, self1) ←
        pool.Run.send { self with session := (some session2) } val
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        match val1 with
        | pool.Next.Send message => ok (core.result.Result.Ok message, self1)
        | pool.Next.Write _ =>
          ok (core.result.Result.Err error.Abort.State, self1)
        | pool.Next.Ready =>
          ok (core.result.Result.Err error.Abort.State, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r2, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r1, { self with session := (some session2) })

/-- [glaze_lasting::pool::{glaze_lasting::pool::Run}::entry_of]:
    Source: 'glaze/lasting/src/pool.rs' -/
def _root_.glaze_lasting.pool.Run.entry_of
  (self : pool.Run) (entries : Slice Std.U8) (l : Std.Usize) (b : Std.Usize) :
  Result (Slice Std.U8)
  := do
  let i ← pool.Request.entry self.request
  let i1 ← i * l
  let i2 ← strings.SHORT * b
  let «at» ← i1 + i2
  let i3 ← «at» + strings.SHORT
  core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
    Std.U8) entries { start := «at», «end» := i3 }

end glaze_lasting
