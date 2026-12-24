-- Written by code/translate.sh from the crate glaze-joined. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeJoinedPool.Types
import Rust.GlazeJoinedPool.Funs.Gates
import Rust.GlazeJoinedPool.Funs.Listing
import Rust.GlazeJoinedPool.Funs.Place
import Rust.GlazeJoinedPool.Funs.Tossed
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_joined

variable [X : Ext]

/-- [glaze_joined::pool::{impl core::ops::drop::Drop for glaze_joined::pool::Ready}::drop]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Ready.Insts.CoreOpsDropDrop.drop
  (self : pool.Ready) : Result pool.Ready := do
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
  let v4 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) self.leaves
  let a ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      glaze_proof.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.nu
  let v5 ←
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes) self.halves
  ok
    {
      self
        with
        e := v,
        mu := v1,
        seeds := v2,
        caps := v3,
        leaves := v4,
        nu := a,
        halves := v5
    }

/-- [glaze_joined::pool::DESIGN]
    Source: 'glaze/joined/src/pool.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.pool.DESIGN : Array Std.U8 8#usize :=
  Array.make 8#usize [
    103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 106#u8, 110#u8
    ]

/-- [glaze_joined::pool::DESIGN_ON_SQUARES]
    Source: 'glaze/joined/src/pool.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.pool.DESIGN_ON_SQUARES : Array Std.U8 8#usize :=
  Array.make 8#usize [
    103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 115#u8, 113#u8
    ]

/-- [glaze_joined::pool::START]
    Source: 'glaze/joined/src/pool.rs' -/
@[global_simps, irreducible] def _root_.glaze_joined.pool.START : Std.U8 := 0#u8

/-- [glaze_joined::pool::MOST_BLOCKS]
    Source: 'glaze/joined/src/pool.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.pool.MOST_BLOCKS : Result Std.Usize := 1#usize <<< 16#i32

/-- [glaze_joined::pool::LONGEST]
    Source: 'glaze/joined/src/pool.rs' -/
@[global_simps, irreducible]
def _root_.glaze_joined.pool.LONGEST : Result (Array Std.Usize 2#usize) := do
  let i ← 1#usize <<< 10#i32
  ok (Array.make 2#usize [ 23#usize, i ])

/-- [glaze_joined::pool::{glaze_joined::pool::Ready}::public]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Ready.public (self : pool.Ready) : Result pool.Public := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.set
  ok { sid := self.sid, last := self.last, set := v, blocks := self.blocks }

/-- [glaze_joined::pool::{impl core::cmp::PartialEq<glaze_joined::pool::Family> for glaze_joined::pool::Family}::eq]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Family.Insts.CoreCmpPartialEqFamily.eq
  (self : pool.Family) (other : pool.Family) : Result Bool := do
  let self1 := read_discriminant self
  let other1 := read_discriminant other
  ok (self1 = other1)

/-- [glaze_joined::pool::{glaze_joined::pool::Plan}::layout]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Plan.layout (self : pool.Plan) : Result moulin_mpc.layout.Layout := do
  match self with
  | pool.Plan.Kinds p => place.Placement.impl.layout p
  | pool.Plan.Squares p => slots.Slots.impl.layout p

/-- [glaze_joined::pool::{glaze_joined::pool::Steps}::stage]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Steps.stage
  (self : pool.Steps) (program : moulin_mpc.program.Program) :
  Result ((core.result.Result Bool moulin_mpc.error.Abort) × pool.Steps ×
    moulin_mpc.program.Program)
  := do
  match self with
  | pool.Steps.Kinds x =>
    let (r, x1, program1) ← gates.Gates.impl.stage x program
    ok (r, pool.Steps.Kinds x1, program1)
  | pool.Steps.Squares x =>
    let (r, x1, program1) ← squares.Squares.impl.stage x program
    ok (r, pool.Steps.Squares x1, program1)

/-- [glaze_joined::pool::{glaze_joined::pool::Steps}::keep]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Steps.keep
  (self : pool.Steps) (program : moulin_mpc.program.Program) :
  Result listing.Shares
  := do
  match self with
  | pool.Steps.Kinds x => gates.Gates.keep x program
  | pool.Steps.Squares x => squares.Squares.keep x program

/-- [glaze_joined::pool::{glaze_joined::pool::Steps}::links]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Steps.links
  (self : pool.Steps) (program : moulin_mpc.program.Program)
  (lambda : Array (Array glaze_proof.field.Fp 4#usize) 4#usize) :
  Result moulin_mpc.program.Program
  := do
  match self with
  | pool.Steps.Kinds x => gates.Gates.links x program lambda
  | pool.Steps.Squares x => squares.Squares.links x program lambda

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::of]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Request.of
  (group : keys.Group) (set : Slice Std.Usize) (blocks1 : Std.Usize)
  (family : pool.Family) :
  Result pool.Request
  := do
  let gp ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let v ← alloc.slice.Slice.to_vec core.clone.CloneUsize set
  let gp1 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp2 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp3 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp4 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let i ← form.Form.secret gp4.row.form
  let gp5 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let b ← form.Form.tossed gp5.row.form
  let gp6 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp7 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  let gp8 ← keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref group
  ok
    {
      setting :=
        {
          set := v,
          group := gp1.digest,
          «name» := gp2.name,
          blocks := blocks1,
          per_block := gp.row.core.per_block,
          threshold := gp.row.core.t,
          layout := gp3.follows.numbers.layout,
          secret := i,
          tossed := b
        },
      chain := gp.row.core.chain,
      far := gp6.follows.far,
      comb := gp7.row.comb,
      signers := gp.row.core.signers,
      parties := gp.row.core.n,
      form := gp8.row.form,
      family
    }

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::new]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Request.new
  (group : keys.Group) (set : Slice Std.Usize) (blocks1 : Std.Usize) :
  Result pool.Request
  := do
  pool.Request.of group set blocks1 pool.Family.Kinds

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::setting]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Request.impl.setting
  (self : pool.Request) : Result listing.Setting := do
  ok self.setting

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::task]: loop body 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.pool.Request.task_loop0.body
  (counts : Array Std.U32 4#usize) (iter : core.ops.range.Range Std.Usize)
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
    let a ← lift (core.num.U32.to_le_bytes i1)
    let s ← lift (Array.to_slice a)
    let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
    ok (cont (iter1, bytes1))

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::task]: loop 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_joined.pool.Request.task_loop0
  (iter : core.ops.range.Range Std.Usize) (counts : Array Std.U32 4#usize)
  (bytes : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, bytes1) => pool.Request.task_loop0.body counts iter1 bytes1)
    (iter, bytes)

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::task]: loop body 1:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.pool.Request.task_loop1.body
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

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::task]: loop 1:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_joined.pool.Request.task_loop1
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (signers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, signers1) => pool.Request.task_loop1.body v iter1 signers1)
    (iter, signers)

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::task]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Request.task
  (self : pool.Request) (plan : pool.Plan) : Result moulin_mpc.task.Task := do
  let «name» := Array.repeat 64#usize 0#u8
  let i ← lift (UScalar.cast .U32 self.setting.blocks)
  let i1 ← lift (UScalar.cast .U32 self.setting.per_block)
  let i2 ← lift (UScalar.cast .U32 self.chain)
  let i3 ← lift (UScalar.cast .U32 self.comb)
  let bytes := alloc.vec.Vec.with_capacity Std.U8 16#usize
  let s ← lift (Array.to_slice (Array.make 4#usize [ i, i1, i2, i3 ]))
  let i4 := Slice.len s
  let bytes1 ←
    pool.Request.task_loop0 { start := 0#usize, «end» := i4 }
      (Array.make 4#usize [ i, i1, i2, i3 ]) bytes
  let s1 := alloc.vec.Vec.deref bytes1
  let a ← lift (core.num.U64.to_le_bytes self.far)
  let s2 ← lift (Array.to_slice a)
  let s3 ← lift (Array.to_slice self.setting.name)
  let s4 ← lift (Array.to_slice (Array.make 3#usize [ s1, s2, s3 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/pool-task") s4
  let (s5, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
  let (_, s6) ← glaze.draw.Draw.fill d s5
  let (name1, design) ←
    match plan with
    | pool.Plan.Kinds _ =>
      let name2 := to_slice_mut_back s6
      ok (name2, pool.DESIGN)
    | pool.Plan.Squares p =>
      do
      let name2 := to_slice_mut_back s6
      let shape ← slots.Shape.bytes p.shape
      let s7 ← lift (Array.to_slice name2)
      let s8 ← lift (Array.to_slice shape)
      let s9 ← lift (Array.to_slice (Array.make 2#usize [ s7, s8 ]))
      let d1 ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/squares-task") s9
      let (s10, to_slice_mut_back1) ← lift (Array.to_slice_mut name2)
      let (_, s11) ← glaze.draw.Draw.fill d1 s10
      let name3 := to_slice_mut_back1 s11
      ok (name3, pool.DESIGN_ON_SQUARES)
  let i5 := alloc.vec.Vec.len self.setting.set
  let signers := alloc.vec.Vec.with_capacity Std.U8 i5
  let i6 := alloc.vec.Vec.len self.setting.set
  let signers1 ←
    pool.Request.task_loop1 { start := 0#usize, «end» := i6 } self.setting.set
      signers
  ok
    {
      design,
      kind := moulin_mpc.task.Kind.Batch,
      attempts := 0#u8,
      committee := self.setting.group,
      signers := signers1,
      «name» := (some name1),
      resharing := none
    }

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::seed]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Request.seed
  (self : pool.Request) : Result (Array Std.U8 64#usize) := do
  let seed := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice self.setting.group)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/engine-crs") s1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
  let (_, s3) ← glaze.draw.Draw.fill d s2
  ok (to_slice_mut_back s3)

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::placement]: loop body 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.pool.Request.placement_loop.body
  (i : Std.Usize) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (fits : Bool) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Bool) Bool)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done fits)
  | some i1 =>
    let i2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v
        i1
    let (iter2, b) ←
      if i2 < 128#usize
      then
        do
        let i3 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
            v i1
        if i3 < i
        then
          let b1 : Bool ←
            if i1 = 0#usize
            then ok true
            else
              do
              let i4 ← i1 - 1#usize
              let i5 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.Usize) v i4
              let i6 ←
                alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                  Std.Usize) v i1
              ok (i5 < i6)
          ok (iter1, b1)
        else ok (iter1, false)
      else ok (iter1, false)
    ok (cont (iter2, fits && b))

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::placement]: loop 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_joined.pool.Request.placement_loop
  (iter : core.ops.range.Range Std.Usize) (i : Std.Usize)
  (v : alloc.vec.Vec Std.Usize) (fits : Bool) :
  Result Bool
  := do
  loop
    (fun (iter1, fits1) => pool.Request.placement_loop.body i v iter1 fits1)
    (iter, fits)

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::placement]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Request.placement
  (self : pool.Request) :
  Result (core.result.Result pool.Plan moulin_mpc.error.Abort)
  := do
  let i := alloc.vec.Vec.len self.setting.set
  let fits : Bool ←
    if i >= 2#usize
    then
      let i1 := alloc.vec.Vec.len self.setting.set
      if i1 = self.signers
      then do
           let i2 ← pool.MOST_BLOCKS
           ok (self.setting.blocks <= i2)
      else ok false
    else ok false
  let a ← pool.LONGEST
  let i1 ← Array.index_usize a 0#usize
  let b : Bool ←
    if self.chain <= i1
    then
      do
      let a1 ← pool.LONGEST
      let i2 ← Array.index_usize a1 1#usize
      ok (self.setting.per_block <= i2)
    else ok false
  let b1 : Bool ←
    if self.setting.threshold >= 2#usize
    then
      let i2 := alloc.vec.Vec.len self.setting.set
      ok (self.setting.threshold <= i2)
    else ok false
  let i2 := alloc.vec.Vec.len self.setting.set
  let fits1 ←
    pool.Request.placement_loop { start := 0#usize, «end» := i2 } self.parties
      self.setting.set ((fits && b) && b1)
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task fits1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let quartets ← listing.Setting.quartets self.setting
    let tree1 ←
      pool.Family.Insts.CoreCmpPartialEqFamily.eq self.family pool.Family.Tree
    let b2 ←
      pool.Family.Insts.CoreCmpPartialEqFamily.eq self.family pool.Family.Kinds
    if b2
    then
      let o ← place.Placement.new quartets self.chain self.comb
      let r1 ← core.option.Option.ok_or o moulin_mpc.error.Abort.Task
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (pool.Plan.Kinds val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Plan (core.convert.FromSame moulin_mpc.error.Abort) residual
    else
      let b3 ←
        form.Form.Insts.CoreCmpPartialEqForm.eq self.form form.Form.PLAIN
      let b4 : Bool ←
        if b3
        then ok true
        else form.Form.Insts.CoreCmpPartialEqForm.eq self.form form.Form.TOSSED
      let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i3 := alloc.vec.Vec.len self.setting.set
        let o ← slots.choose quartets self.chain self.comb i3 tree1
        let r2 ← core.option.Option.ok_or o moulin_mpc.error.Abort.Task
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let o1 ← slots.Slots.new quartets self.chain self.comb val
          let r3 ← core.option.Option.ok_or o1 moulin_mpc.error.Abort.Task
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (pool.Plan.Squares val1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              pool.Plan (core.convert.FromSame moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            pool.Plan (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          pool.Plan (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      pool.Plan (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::expand]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Request.expand
  (self : pool.Request) (crs : moulin_mpc.crs.Crs) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) ×
    moulin_mpc.crs.Crs)
  := do
  let r ← pool.Request.placement self
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← pool.Request.seed self
    let t ← pool.Request.task self val
    let s := alloc.vec.Vec.deref t.signers
    let l ← pool.Plan.layout val
    let crs1 ← moulin_mpc.crs.Crs.expand_for crs (some a) s l
    ok (core.result.Result.Ok (), crs1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, crs)

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::place_of]: loop body 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.pool.Request.place_of_loop.body
  (key : keys.Key) (v : alloc.vec.Vec Std.Usize)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done «at»)
  | some i =>
    let i1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize) v i
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    if i1 = kp.id
    then ok (cont (iter1, i))
    else ok (cont (iter1, «at»))

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::place_of]: loop 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_joined.pool.Request.place_of_loop
  (iter : core.ops.range.Range Std.Usize) (key : keys.Key)
  (v : alloc.vec.Vec Std.Usize) («at» : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, at1) => pool.Request.place_of_loop.body key v iter1 at1)
    (iter, «at»)

/-- [glaze_joined::pool::{glaze_joined::pool::Request}::place_of]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Request.place_of
  (self : pool.Request) (key : keys.Key) :
  Result (core.result.Result Std.Usize moulin_mpc.error.Abort)
  := do
  let «at» := alloc.vec.Vec.len self.setting.set
  let i := alloc.vec.Vec.len self.setting.set
  let at1 ←
    pool.Request.place_of_loop { start := 0#usize, «end» := i } key
      self.setting.set «at»
  let i1 := alloc.vec.Vec.len self.setting.set
  let b : Bool ←
    if at1 < i1
    then
      do
      let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let i2 := alloc.vec.Vec.len kp.pairs
      let i3 := alloc.vec.Vec.len self.setting.set
      let i4 ← i3 - 1#usize
      let i5 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          self.setting.set i4
      ok (i2 > i5)
    else ok false
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let b1 ←
      core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 kp.group
        self.setting.group
    let b2 : Bool ←
      if b1
      then
        do
        let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
        let b3 ←
          alloc.vec.partial_eq.PartialEqVec.eq core.cmp.PartialEqUsize 
            kp1.set self.setting.set
        if b3
        then
          let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
          let i2 ← Array.index_usize self.setting.name 0#usize
          ok (kp2.row = i2)
        else ok false
      else ok false
    let r1 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let b3 ← form.Form.Insts.CoreCmpPartialEqForm.eq kp1.form self.form
      let r2 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
        let s := alloc.vec.Vec.deref kp2.pairs
        let kp3 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
        let s1 := alloc.vec.Vec.deref kp3.set
        let kp4 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
        let b4 ← keys.keys_apart s s1 kp4.id
        let r3 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          ok (core.result.Result.Ok at1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Std.Usize (core.convert.FromSame moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Std.Usize (core.convert.FromSame moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Std.Usize (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      Std.Usize (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [glaze_joined::pool::by_place]: loop body 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.pool.by_place_loop.body
  (key : keys.Key) (iter : core.ops.range.Range Std.Usize)
  (keys1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys1)
  | some place1 =>
    let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    let i ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
        kp.set place1
    let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
    if i != kp1.id
    then
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) keys1
      let i1 ← moulin_mpc.channel.PAIR_KEY * place1
      let i2 ← place1 + 1#usize
      let i3 ← moulin_mpc.channel.PAIR_KEY * i2
      let (s, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v { start := i1, «end» := i3 }
      let kp2 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let kp3 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
      let i4 ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.Usize)
          kp3.set place1
      let a ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array
          Std.U8 32#usize)) kp2.pairs i4
      let s1 ← lift (Array.to_slice a)
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let v1 := index_mut_back s2
      let keys2 := deref_mut_back v1
      ok (cont (iter1, keys2))
    else ok (cont (iter1, keys1))

/-- [glaze_joined::pool::by_place]: loop 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_joined.pool.by_place_loop
  (iter : core.ops.range.Range Std.Usize) (key : keys.Key)
  (keys1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys2) => pool.by_place_loop.body key iter1 keys2)
    (iter, keys1)

/-- [glaze_joined::pool::by_place]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.by_place
  (key : keys.Key) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let i := alloc.vec.Vec.len kp.set
  let i1 ← moulin_mpc.channel.PAIR_KEY * i
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i1
  let keys1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let kp1 ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let i2 := alloc.vec.Vec.len kp1.set
  pool.by_place_loop { start := 0#usize, «end» := i2 } key keys1

/-- [glaze_joined::pool::engine_keys]: loop body 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.pool.engine_keys_loop.body
  (pairs : Slice Std.U8) (own : Std.Usize)
  (iter : core.ops.range.Range Std.Usize)
  (keys1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
    (moulin_core.secret.Secret (alloc.vec.Vec Std.U8)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys1)
  | some place1 =>
    if place1 != own
    then
      let start ← moulin_mpc.channel.PAIR_KEY * place1
      let i ← place1 + 1#usize
      let «end» ← moulin_mpc.channel.PAIR_KEY * i
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) pairs
          { start, «end» }
      let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
      let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/engine-pair") s1
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) keys1
      let (s2, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice
          Std.U8) v { start, «end» }
      let (_, s3) ← glaze.draw.Draw.fill d s2
      let v1 := index_mut_back s3
      let keys2 := deref_mut_back v1
      ok (cont (iter1, keys2))
    else ok (cont (iter1, keys1))

/-- [glaze_joined::pool::engine_keys]: loop 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_joined.pool.engine_keys_loop
  (iter : core.ops.range.Range Std.Usize) (pairs : Slice Std.U8)
  (own : Std.Usize) (keys1 : moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  loop
    (fun (iter1, keys2) => pool.engine_keys_loop.body pairs own iter1 keys2)
    (iter, keys1)

/-- [glaze_joined::pool::engine_keys]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.engine_keys
  (pairs : Slice Std.U8) (own : Std.Usize) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec Std.U8))
  := do
  let i := Slice.len pairs
  let v ← alloc.vec.from_elem core.clone.CloneU8 0#u8 i
  let keys1 ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      U8.Insts.ZeroizeDefaultIsZeroes) v
  let i1 := Slice.len pairs
  let i2 ← i1 / moulin_mpc.channel.PAIR_KEY
  pool.engine_keys_loop { start := 0#usize, «end» := i2 } pairs own keys1

/-- [glaze_joined::pool::lister]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.lister
  (setting : listing.Setting) (place1 : Std.Usize) (key : keys.Key)
  (coins : Array Std.U8 64#usize) :
  Result listing.Lister
  := do
  let kappa ← keys.Key.kappa key
  let out ← listing.Lister.new setting place1 kappa coins
  let _ ←
    Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
      I32.Insts.ZeroizeDefaultIsZeroes) kappa
  ok out

/-- [glaze_joined::pool::listed]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.listed (bytes : Std.Usize) : Result moulin_mpc.wire.Field := do
  let v ← moulin_core.pack.Vector.bytes bytes
  let s ← lift (Array.to_slice (Array.make 1#usize [ v ]))
  moulin_mpc.wire.Field.new moulin_mpc.wire.Route.Listed s

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::new]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.new
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (channel : moulin_mpc.channel.Channel) (coins : moulin_mpc.coins.Coins)
  (place1 : pool.Plan) (request : pool.Request) (own : Option pool.Own) :
  Result (pool.Pool E)
  := do
  let l ← pool.Plan.layout place1
  let prep ← moulin_mpc.prep.Prep.new moulin_mpcengineEngineInst l
  let gates1 ←
    match place1 with
    | pool.Plan.Kinds p =>
      do
      let g ← gates.Gates.new p request.far
      ok (pool.Steps.Kinds g)
    | pool.Plan.Squares p =>
      do
      let s ← squares.Squares.new p request.far
      ok (pool.Steps.Squares s)
  let s ← listing.Setting.Insts.CoreCloneClone.clone request.setting
  ok
    {
      channel,
      coins,
      prep,
      gates := gates1,
      phase := (pool.Phase.Engine 0#usize),
      setting := s,
      own
    }

/-- [glaze_joined::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, alloc::boxed::Box<glaze_joined::pool::Ready>, glaze_joined::pool::Public> for glaze_joined::pool::Pool<E>}::coordinator_result]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.coordinator_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) :
  Result ((core.result.Result pool.Public moulin_mpc.error.Abort) × (pool.Pool
    E))
  := do
  let v ← alloc.vec.CloneVec.clone core.clone.CloneUsize self.setting.set
  ok (core.result.Result.Ok
    {
      sid := self.channel.sid,
      last := self.channel.digest,
      set := v,
      blocks := self.setting.blocks
    }, self)

/-- [glaze_joined::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, alloc::boxed::Box<glaze_joined::pool::Ready>, glaze_joined::pool::Public> for glaze_joined::pool::Pool<E>}::party_result]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.party_result
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) :
  Result ((core.result.Result pool.Ready moulin_mpc.error.Abort) × (pool.Pool
    E))
  := do
  let (o, o1) := core.option.Option.take self.own
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, _) ← listing.Lister.ready val.lister self.channel.digest
    ok (r1, { self with own := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        pool.Ready (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, { self with own := o1 })

/-- [glaze_joined::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, alloc::boxed::Box<glaze_joined::pool::Ready>, glaze_joined::pool::Public> for glaze_joined::pool::Pool<E>}::hand_out]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.hand_out
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (sums : Slice Std.U64) :
  Result (alloc.vec.Vec (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let i ← moulin_mpc.parties.Parties.count self.channel.parties
  moulin_mpc.prep.Prep.hand_out moulin_mpcengineEngineInst self.prep i sums

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::settle]: loop body 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.pool.Pool.settle_loop.body
  (sums : alloc.vec.Vec moulin_core.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (links : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_proof.field.Fp)) (alloc.vec.Vec glaze_proof.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done links)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) sums i
    let i1 ← moulin_core.field.Fp.value f
    let f1 ← glaze_proof.field.Fp.new i1
    let links1 ← alloc.vec.Vec.push links f1
    ok (cont (iter1, links1))

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::settle]: loop 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_joined.pool.Pool.settle_loop
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec moulin_core.field.Fp)
  (links : alloc.vec.Vec glaze_proof.field.Fp) :
  Result (alloc.vec.Vec glaze_proof.field.Fp)
  := do
  loop
    (fun (iter1, links1) => pool.Pool.settle_loop.body sums iter1 links1)
    (iter, links)

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::settle]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.settle
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  let sums ←
    moulin_mpc.channel.Landed.values
      moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
  let s := alloc.vec.Vec.deref sums
  let p ← moulin_mpc.program.Program.receive self.prep.program s
  match self.own with
  | none =>
    let (r, p1, c) ←
      moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst
        { self.prep with program := p } 0#usize crs self.channel self.coins
        landed
    ok (r,
      { self with coins := c, prep := p1, phase := (pool.Phase.Check 0#usize) })
  | some own =>
    let i := alloc.vec.Vec.len sums
    let links := alloc.vec.Vec.with_capacity glaze_proof.field.Fp i
    let i1 := alloc.vec.Vec.len sums
    let links1 ←
      pool.Pool.settle_loop { start := 0#usize, «end» := i1 } sums links
    let s1 := alloc.vec.Vec.deref links1
    let s2 ← moulin_mpc.channel.Landed.impl.common landed 1#usize
    let (r, l) ← listing.Lister.settle own.lister s1 s2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (r1, p1, c) ←
        moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst
          { self.prep with program := p } 0#usize crs self.channel self.coins
          landed
      ok (r1,
        {
          self
            with
            coins := c,
            prep := p1,
            phase := (pool.Phase.Check 0#usize),
            own := (some { own with lister := l })
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1,
        {
          self
            with
            prep := { self.prep with program := p },
            phase := (pool.Phase.Check 0#usize),
            own := (some { own with lister := l })
        })

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::link]: loop body 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop_body]
def _root_.glaze_joined.pool.Pool.link_loop.body
  (shares : alloc.vec.Vec glaze_proof.field.Fp)
  (iter : core.ops.range.Range Std.Usize)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    moulin_core.field.Fp)) (alloc.vec.Vec moulin_core.field.Fp))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some i =>
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_proof.field.Fp) shares i
    let i1 ← glaze_proof.field.Fp.to_u64 f
    let i2 ← lift (UScalar.hcast .I64 i1)
    let f1 ← moulin_core.field.Fp.from_i64 i2
    let values1 ← alloc.vec.Vec.push values f1
    ok (cont (iter1, values1))

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::link]: loop 0:
    Source: 'glaze/joined/src/pool.rs' -/
@[rust_loop]
def _root_.glaze_joined.pool.Pool.link_loop
  (iter : core.ops.range.Range Std.Usize)
  (shares : alloc.vec.Vec glaze_proof.field.Fp)
  (values : alloc.vec.Vec moulin_core.field.Fp) :
  Result (alloc.vec.Vec moulin_core.field.Fp)
  := do
  loop
    (fun (iter1, values1) => pool.Pool.link_loop.body shares iter1 values1)
    (iter, values)

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::link]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.link
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  let a := Array.repeat 4#usize glaze_proof.field.Fp.ZERO
  let lambda := Array.repeat 4#usize a
  match self.own with
  | none =>
    let p ← pool.Steps.links self.gates self.prep.program lambda
    let i ← listing.Setting.quartets self.setting
    let i1 ← 4#usize * i
    let f ← moulin_mpc.wire.Field.values i1
    let i2 ← listing.Setting.tied self.setting
    let f1 ← pool.listed i2
    let y ←
      lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array
        moulin_mpc.wire.Field 2#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r ←
      moulin_mpc.channel.Round.with_first ret (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8))
    ok (core.result.Result.Ok r,
      {
        self
          with
          prep := { self.prep with program := p }, phase := pool.Phase.Link
      })
  | some own =>
    let s ← moulin_mpc.channel.Landed.impl.common landed 0#usize
    let (r, l) ← listing.Lister.link own.lister s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (seed, shares, entry) := val
      let i := alloc.vec.Vec.len shares
      let values := alloc.vec.Vec.with_capacity moulin_core.field.Fp i
      let i1 := alloc.vec.Vec.len shares
      let values1 ←
        pool.Pool.link_loop { start := 0#usize, «end» := i1 } shares values
      let s1 := alloc.vec.Vec.deref values1
      let v ←
        moulin_core.pack.write_values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar s1
      let y ←
        lift (Std.Array.to_slice (Array.make 2#usize [ v, entry ] : Array
          (alloc.vec.Vec Std.U8) 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      let lambda1 ← toss.lambda seed
      let p ← pool.Steps.links self.gates self.prep.program lambda1
      let i2 ← listing.Setting.quartets self.setting
      let i3 ← 4#usize * i2
      let f ← moulin_mpc.wire.Field.values i3
      let i4 ← listing.Setting.tied self.setting
      let f1 ← pool.listed i4
      let y1 ←
        lift (Std.Array.to_slice (Array.make 2#usize [ f, f1 ] : Array
          moulin_mpc.wire.Field 2#usize))
      let ret1 := alloc.slice.Slice.into_vec y1
      let r1 ← moulin_mpc.channel.Round.with_first ret1 ret
      ok (core.result.Result.Ok r1,
        {
          self
            with
            prep := { self.prep with program := p },
            phase := pool.Phase.Link,
            own := (some { own with lister := l })
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1,
        {
          self
            with
            phase := pool.Phase.Link, own := (some { own with lister := l })
        })

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::toss]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.toss
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  match self.own with
  | none =>
    let f ← pool.listed self.setting.secret
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r ←
      moulin_mpc.channel.Round.with_first ret (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8))
    ok (core.result.Result.Ok r, { self with phase := pool.Phase.Toss })
  | some own =>
    let s ← moulin_mpc.channel.Landed.impl.common landed 0#usize
    let (r, l) ← listing.Lister.toss own.lister s self.channel.digest
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let data ←
        alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) val
      let f ← pool.listed self.setting.secret
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let r1 ← moulin_mpc.channel.Round.with_first ret data
      ok (core.result.Result.Ok r1,
        {
          self
            with
            phase := pool.Phase.Toss, own := (some { own with lister := l })
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1,
        {
          self
            with
            phase := pool.Phase.Toss, own := (some { own with lister := l })
        })

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::list]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.list
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  match self.own with
  | none =>
    let i ← listing.Setting.entry self.setting
    let f ← pool.listed i
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r ←
      moulin_mpc.channel.Round.with_first ret (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8))
    ok (core.result.Result.Ok r, { self with phase := pool.Phase.List })
  | some own =>
    let shares ← pool.Steps.keep self.gates self.prep.program
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) own.pairs
    let s := alloc.vec.Vec.deref v
    let s1 := alloc.vec.Vec.deref self.setting.set
    let shares1 ← listing.pad shares s self.channel.place s1 self.channel.sid
    let s2 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        U8.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new Std.U8)
    let (r, l) ← listing.Lister.impl.list own.lister self.channel.sid shares1
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let data ←
        alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) val
      let i ← listing.Setting.entry self.setting
      let f ← pool.listed i
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let r1 ← moulin_mpc.channel.Round.with_first ret data
      ok (core.result.Result.Ok r1,
        {
          self
            with
            phase := pool.Phase.List,
            own := (some { pairs := s2, lister := l })
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1,
        {
          self
            with
            phase := pool.Phase.List,
            own := (some { pairs := s2, lister := l })
        })

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::early]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.early
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  match self.own with
  | none =>
    let f ← pool.listed tossed.SECRET
    let y ←
      lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
        moulin_mpc.wire.Field 1#usize))
    let ret := alloc.slice.Slice.into_vec y
    let r ←
      moulin_mpc.channel.Round.with_first ret (alloc.vec.Vec.new (alloc.vec.Vec
        Std.U8))
    ok (core.result.Result.Ok r, { self with phase := pool.Phase.Early })
  | some own =>
    let s ← moulin_mpc.channel.Landed.impl.common landed 0#usize
    let (r, l) ← listing.Lister.impl.early own.lister s self.channel.digest
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let data ←
        alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8)) val
      let f ← pool.listed tossed.SECRET
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      let r1 ← moulin_mpc.channel.Round.with_first ret data
      ok (core.result.Result.Ok r1,
        {
          self
            with
            phase := pool.Phase.Early, own := (some { own with lister := l })
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          moulin_mpc.channel.Round (core.convert.FromSame
          moulin_mpc.error.Abort) residual
      ok (r1,
        {
          self
            with
            phase := pool.Phase.Early, own := (some { own with lister := l })
        })

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::program]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.program
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  let (r, s, p) ← pool.Steps.stage self.gates self.prep.program
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if val
    then
      let r1 ←
        moulin_mpc.prep.Prep.opening moulin_mpcengineEngineInst
          { self.prep with program := p } self.channel
      ok (core.result.Result.Ok r1,
        {
          self
            with
            prep := { self.prep with program := p },
            gates := s,
            phase := pool.Phase.Program
        })
    else
      if self.setting.tossed
      then
        match self.own with
        | none =>
          let i ← listing.Setting.rooted self.setting
          let f ← pool.listed i
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
              moulin_mpc.wire.Field 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let r1 ←
            moulin_mpc.channel.Round.with_first ret (alloc.vec.Vec.new
              (alloc.vec.Vec Std.U8))
          ok (core.result.Result.Ok r1,
            {
              self
                with
                prep := { self.prep with program := p },
                gates := s,
                phase := pool.Phase.Roots
            })
        | some own =>
          let (r1, l) ← listing.Lister.impl.roots own.lister self.channel.sid
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let data ←
              alloc.vec.Vec.push (alloc.vec.Vec.new (alloc.vec.Vec Std.U8))
                val1
            let i ← listing.Setting.rooted self.setting
            let f ← pool.listed i
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
                moulin_mpc.wire.Field 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let r2 ← moulin_mpc.channel.Round.with_first ret data
            ok (core.result.Result.Ok r2,
              {
                self
                  with
                  prep := { self.prep with program := p },
                  gates := s,
                  phase := pool.Phase.Roots,
                  own := (some { own with lister := l })
              })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                moulin_mpc.channel.Round (core.convert.FromSame
                moulin_mpc.error.Abort) residual
            ok (r2,
              {
                self
                  with
                  prep := { self.prep with program := p },
                  gates := s,
                  phase := pool.Phase.Roots,
                  own := (some { own with lister := l })
              })
      else
        pool.Pool.list moulin_mpcengineEngineInst
          {
            self
              with
              prep := { self.prep with program := p },
              gates := s,
              phase := pool.Phase.Program
          }
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.channel.Round (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1,
      {
        self
          with
          prep := { self.prep with program := p },
          gates := s,
          phase := pool.Phase.Program
      })

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::engine]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.engine
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (crs : moulin_mpc.crs.Crs) (number : Std.Usize)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.channel.Round moulin_mpc.error.Abort)
    × (pool.Pool E))
  := do
  let (before, step) ←
    match number.val with
    | 0 =>
      do
      let f ← moulin_mpc.rounds.commitments 3#usize
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (ret, moulin_mpc.engine.Step.Upload)
    | 1 =>
      do
      let f ← moulin_mpc.rounds.toss 1#u8
      let y ←
        lift (Std.Array.to_slice (Array.make 1#usize [ f ] : Array
          moulin_mpc.wire.Field 1#usize))
      let ret := alloc.slice.Slice.into_vec y
      ok (ret, moulin_mpc.engine.Step.JointKey)
    | _ =>
      ok (alloc.vec.Vec.new moulin_mpc.wire.Field,
        moulin_mpc.engine.Step.Multiply)
  let self1 ←
    if number = 1#usize
    then
      do
      let t ← moulin_mpc.toss.Tosses.keep self.prep.tosses landed 0#usize
      ok { self with prep := { self.prep with tosses := t } }
    else ok self
  if self1.channel.is_party
  then
    match number.val with
    | 0 =>
      let c ← moulin_mpc.coins.Coins.derive self1.coins self1.channel.sid
      let (r, p) ←
        moulin_mpc.prep.Prep.upload moulin_mpcengineEngineInst self1.prep crs
          self1.channel c
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst p
        let i ← moulin_mpc.parties.Parties.count self1.channel.parties
        let fields ←
          moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i
            (alloc.vec.Vec.new moulin_mpc.wire.Field)
        let i1 ← 0#usize + 1#usize
        let r1 ← moulin_mpc.channel.Round.with_first fields val
        ok (core.result.Result.Ok r1,
          { self1 with coins := c, prep := p, phase := (pool.Phase.Engine i1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r1, { self1 with coins := c, prep := p })
    | 1 =>
      let (r, p) ←
        moulin_mpc.prep.Prep.key moulin_mpcengineEngineInst self1.prep
          self1.channel self1.coins landed 1#usize
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst p
        let i ← moulin_mpc.parties.Parties.count self1.channel.parties
        let fields ←
          moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i
            (alloc.vec.Vec.new moulin_mpc.wire.Field)
        let i1 ← 1#usize + 1#usize
        let r1 ← moulin_mpc.channel.Round.with_first fields val
        ok (core.result.Result.Ok r1,
          { self1 with prep := p, phase := (pool.Phase.Engine i1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r1, { self1 with prep := p })
    | _ =>
      let (r, p) ←
        moulin_mpc.prep.Prep.multiply moulin_mpcengineEngineInst self1.prep crs
          self1.channel self1.coins landed
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst p
        let i ← moulin_mpc.parties.Parties.count self1.channel.parties
        let fields ←
          moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i
            (alloc.vec.Vec.new moulin_mpc.wire.Field)
        let i1 ← number + 1#usize
        let r1 ← moulin_mpc.channel.Round.with_first fields val
        ok (core.result.Result.Ok r1,
          { self1 with prep := p, phase := (pool.Phase.Engine i1) })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.channel.Round (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r1, { self1 with prep := p })
  else
    let l ←
      moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self1.prep
    let i ← moulin_mpc.parties.Parties.count self1.channel.parties
    let fields ←
      moulin_mpc.rounds.around moulin_mpcengineEngineInst before step l i
        (alloc.vec.Vec.new moulin_mpc.wire.Field)
    let i1 ← number + 1#usize
    let r ←
      moulin_mpc.channel.Round.with_first fields (alloc.vec.Vec.new
        (alloc.vec.Vec Std.U8))
    ok (core.result.Result.Ok r,
      { self1 with phase := (pool.Phase.Engine i1) })

/-- [glaze_joined::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, alloc::boxed::Box<glaze_joined::pool::Ready>, glaze_joined::pool::Public> for glaze_joined::pool::Pool<E>}::step]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) (crs : moulin_mpc.crs.Crs)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result moulin_mpc.session.Next moulin_mpc.error.Abort) ×
    (pool.Pool E))
  := do
  let s := alloc.vec.Vec.deref self.channel.parties.signers
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let held ← moulin_mpc.crs.Crs.holds crs self.channel.crs_seed s l
  let (b, held1) ←
    if self.channel.is_party
    then ok (true, held)
    else ok (false, true)
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task held1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self.phase with
    | pool.Phase.Engine number =>
      if number < 3#usize
      then
        let (r1, self1) ←
          pool.Pool.engine moulin_mpcengineEngineInst
            { self with channel := { self.channel with is_party := b } } crs
            number landed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2, self1)
      else
        let (r1, p) ←
          moulin_mpc.prep.Prep.take_products moulin_mpcengineEngineInst
            self.prep { self.channel with is_party := b } landed 0#usize
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r2, self1) ←
            pool.Pool.program moulin_mpcengineEngineInst
              {
                self
                  with
                  channel := { self.channel with is_party := b }, prep := p
              }
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val),
              self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                moulin_mpc.session.Next (core.convert.FromSame
                moulin_mpc.error.Abort) residual
            ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2,
            {
              self
                with
                channel := { self.channel with is_party := b }, prep := p
            })
    | pool.Phase.Program =>
      let v ←
        moulin_mpc.channel.Landed.values
          moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
      let s1 := alloc.vec.Vec.deref v
      let p ← moulin_mpc.program.Program.receive self.prep.program s1
      let (r1, self1) ←
        pool.Pool.program moulin_mpcengineEngineInst
          {
            self
              with
              channel := { self.channel with is_party := b },
              prep := { self.prep with program := p }
          }
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | pool.Phase.Roots =>
      let (r1, self1) ←
        pool.Pool.early moulin_mpcengineEngineInst
          { self with channel := { self.channel with is_party := b } } landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | pool.Phase.Early =>
      match self.own with
      | none =>
        let (r1, self1) ←
          pool.Pool.list moulin_mpcengineEngineInst
            { self with channel := { self.channel with is_party := b } }
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2, self1)
      | some own =>
        let s1 ← moulin_mpc.channel.Landed.impl.common landed 0#usize
        let (r1, l1) ← listing.Lister.seed own.lister s1
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (r2, self1) ←
            pool.Pool.list moulin_mpcengineEngineInst
              {
                self
                  with
                  channel := { self.channel with is_party := b },
                  own := (some { own with lister := l1 })
              }
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val),
              self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                moulin_mpc.session.Next (core.convert.FromSame
                moulin_mpc.error.Abort) residual
            ok (r3, self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2,
            {
              self
                with
                channel := { self.channel with is_party := b },
                own := (some { own with lister := l1 })
            })
    | pool.Phase.List =>
      let (r1, self1) ←
        pool.Pool.toss moulin_mpcengineEngineInst
          { self with channel := { self.channel with is_party := b } } landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | pool.Phase.Toss =>
      let (r1, self1) ←
        pool.Pool.link moulin_mpcengineEngineInst
          { self with channel := { self.channel with is_party := b } } landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | pool.Phase.Link =>
      let (r1, self1) ←
        pool.Pool.settle moulin_mpcengineEngineInst
          { self with channel := { self.channel with is_party := b } } crs
          landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val), self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            moulin_mpc.session.Next (core.convert.FromSame
            moulin_mpc.error.Abort) residual
        ok (r2, self1)
    | pool.Phase.Check number =>
      let i ← number + 1#usize
      if i = moulin_mpc.prep.CHECK_ROUNDS
      then
        ok (core.result.Result.Ok moulin_mpc.session.Next.Done,
          { self with channel := { self.channel with is_party := b } })
      else
        let i1 ← number + 1#usize
        let i2 ← number + 1#usize
        let (r1, p, c) ←
          moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst 
            self.prep i2 crs { self.channel with is_party := b } self.coins
            landed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (moulin_mpc.session.Next.Round val),
            {
              self
                with
                channel := { self.channel with is_party := b },
                coins := c,
                prep := p,
                phase := (pool.Phase.Check i1)
            })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              moulin_mpc.session.Next (core.convert.FromSame
              moulin_mpc.error.Abort) residual
          ok (r2,
            {
              self
                with
                channel := { self.channel with is_party := b },
                coins := c,
                prep := p,
                phase := (pool.Phase.Check i1)
            })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        moulin_mpc.session.Next (core.convert.FromSame moulin_mpc.error.Abort)
        residual
    ok (r1, { self with channel := { self.channel with is_party := b } })

/-- [glaze_joined::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, alloc::boxed::Box<glaze_joined::pool::Ready>, glaze_joined::pool::Public> for glaze_joined::pool::Pool<E>}::channel]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.channel
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : pool.Pool E) :
  Result (moulin_mpc.channel.Channel × (moulin_mpc.channel.Channel → pool.Pool
    E))
  := do
  let back := fun c => { self with channel := c }
  ok (self.channel, back)

/-- Trait implementation: [glaze_joined::pool::{impl moulin_mpc::session::Session<moulin_mpc::crs::Crs, alloc::boxed::Box<glaze_joined::pool::Ready>, glaze_joined::pool::Public> for glaze_joined::pool::Pool<E>}]
    Source: 'glaze/joined/src/pool.rs' -/
@[reducible]
def _root_.glaze_joined.pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic {E : Type}
  (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E) :
  moulin_mpc.session.Session (pool.Pool E) moulin_mpc.crs.Crs pool.Ready
  pool.Public := {
  channel := pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.channel
    moulin_mpcengineEngineInst
  served := moulin_mpc.session.Session.served.default pool.Ready pool.Public
  step := pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.step
    moulin_mpcengineEngineInst
  hand_out :=
    pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.hand_out
    moulin_mpcengineEngineInst
  party_result :=
    pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.party_result
    moulin_mpcengineEngineInst
  coordinator_result :=
    pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic.coordinator_result
    moulin_mpcengineEngineInst
}

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::begin]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.begin
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (key : keys.Key) (request : pool.Request)
  (task : Slice Std.U8) (count : Std.U64) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((pool.Pool E) × moulin_mpc.channel.Round)
    moulin_mpc.error.Abort)
  := do
  let r ← pool.Request.placement request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let expected ← pool.Request.task request val
    let r1 ← moulin_mpc.task.Task.is expected task
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let r2 ← pool.Request.place_of request key
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let a ← pool.Request.seed request
        let s := alloc.vec.Vec.deref expected.signers
        let l ← pool.Plan.layout val
        let b ← moulin_mpc.crs.Crs.holds crs (some a) s l
        let r3 ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s1 ← lift (Array.to_slice fresh)
          let b1 ← keys.blank s1
          let r4 ← moulin_mpc.error.check moulin_mpc.error.Abort.Draw (¬ b1)
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let asked ← alloc.slice.Slice.to_vec core.clone.CloneU8 task
            let a1 ← lift (core.num.U64.to_le_bytes count)
            let s2 ← lift (Array.to_slice a1)
            let asked1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 asked s2
            let s3 := alloc.vec.Vec.deref asked1
            let s4 ← lift (Array.to_slice fresh)
            let a2 ← keys.Key.hedge key pool.START s3 s4
            let seed ←
              moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
                64#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) a2
            let a3 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) seed
            let s5 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a3 ()
            let s6 ← lift (Array.to_slice (Array.make 1#usize [ s5 ]))
            let stream ←
              glaze.draw.Draw.new (Rust.toStr "glaze-joined/pool-coins") s6
            let a4 := Array.repeat 192#usize 0#u8
            let parts ←
              moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
                192#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) a4
            let (a5, deref_mut_back) ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 192#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                parts
            let (s7, index_mut_back) ←
              core.array.Array.index_mut (core.ops.index.IndexMutSlice
                (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a5 ()
            let (_, s8) ← glaze.draw.Draw.fill stream s7
            let a6 := Array.repeat 64#usize 0#u8
            let string ←
              moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
                64#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) a6
            let a7 := Array.repeat 64#usize 0#u8
            let later ←
              moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
                64#usize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) a7
            let (a8, deref_mut_back1) ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                string
            let (s9, to_slice_mut_back) ← lift (Array.to_slice_mut a8)
            let a9 := index_mut_back s8
            let parts1 := deref_mut_back a9
            let a10 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 192#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                parts1
            let s10 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a10
                { start := 64#usize, «end» := 128#usize }
            let s11 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
            let (a11, deref_mut_back2) ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                later
            let (s12, to_slice_mut_back1) ← lift (Array.to_slice_mut a11)
            let a12 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 192#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                parts1
            let s13 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a12
                { start := 128#usize }
            let s14 ←
              core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
            let a13 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 192#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                parts1
            let s15 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a13
                { «end» := 64#usize }
            let a14 := to_slice_mut_back s11
            let string1 := deref_mut_back1 a14
            let a15 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                string1
            let coins ← moulin_mpc.coins.Coins.new s15 a15
            let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
            let v1 ← moulin_mpc.coins.Coins.nonce coins expected
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ v1 ] : Array
                (alloc.vec.Vec Std.U8) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            let first ← moulin_mpc.channel.Round.new v ret
            let pairs ← pool.by_place key
            let v2 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) pairs
            let s16 := alloc.vec.Vec.deref v2
            let s17 ← pool.engine_keys s16 val1
            let a16 ← pool.Request.seed request
            let channel ←
              moulin_mpc.channel.Channel.party expected 0#usize val1 s17 (some
                a16)
            let a17 := to_slice_mut_back1 s14
            let later1 := deref_mut_back2 a17
            let a18 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
                (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
                later1
            let l1 ← pool.lister request.setting val1 key a18
            let p ←
              pool.Pool.new moulin_mpcengineEngineInst channel coins val
                request (some { pairs, lister := l1 })
            ok (core.result.Result.Ok (p, first))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((pool.Pool E) × moulin_mpc.channel.Round) (core.convert.FromSame
              moulin_mpc.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((pool.Pool E) × moulin_mpc.channel.Round) (core.convert.FromSame
            moulin_mpc.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((pool.Pool E) × moulin_mpc.channel.Round) (core.convert.FromSame
          moulin_mpc.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((pool.Pool E) × moulin_mpc.channel.Round) (core.convert.FromSame
        moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((pool.Pool E) × moulin_mpc.channel.Round) (core.convert.FromSame
      moulin_mpc.error.Abort) residual

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::party]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.party
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (crs : moulin_mpc.crs.Crs) (key : keys.Key) (request : pool.Request)
  (task : Slice Std.U8) (count : Std.U64) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((moulin_mpc.session.Party (pool.Pool E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let kp ← keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref key
  let b ← form.Form.bare kp.form
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let r1 ←
      pool.Pool.begin moulin_mpcengineEngineInst crs key request task count
        fresh
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (pool1, first) := val
      moulin_mpc.session.Party.begin
        (pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic
        moulin_mpcengineEngineInst) pool1 first
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec Std.U8))
        (core.convert.FromSame moulin_mpc.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Party (pool.Pool E)) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

/-- [glaze_joined::pool::{glaze_joined::pool::Pool<E>}::coordinator]:
    Source: 'glaze/joined/src/pool.rs' -/
def _root_.glaze_joined.pool.Pool.coordinator
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (request : pool.Request) :
  Result (core.result.Result ((moulin_mpc.session.Coordinator (pool.Pool E)) ×
    (alloc.vec.Vec Std.U8)) moulin_mpc.error.Abort)
  := do
  let r ← pool.Request.placement request
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let task ← pool.Request.task request val
    let bytes ← moulin_mpc.task.Task.write task
    let a ← pool.Request.seed request
    let channel ← moulin_mpc.channel.Channel.coordinator task 0#usize (some a)
    let c ← moulin_mpc.coins.Coins.none
    let pool1 ←
      pool.Pool.new moulin_mpcengineEngineInst channel c val request none
    let v ← moulin_mpc.rounds.nonces moulin_mpc.parties.Side.Signers
    let r1 ← moulin_mpc.channel.Round.silent v
    let c1 ←
      moulin_mpc.session.Coordinator.begin
        (pool.Pool.Insts.Moulin_mpcSessionSessionCrsBoxReadyPublic
        moulin_mpcengineEngineInst) pool1 r1
    ok (core.result.Result.Ok (c1, bytes))
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((moulin_mpc.session.Coordinator (pool.Pool E)) × (alloc.vec.Vec Std.U8))
      (core.convert.FromSame moulin_mpc.error.Abort) residual

end glaze_joined
