-- Written by code/translate.sh from the crate glaze-lasting-samples. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeSamplesRounds.Types
import Rust.GlazeSamples.Models
import Rust.GlazeSamplesRounds.Funs.AllocSrcVecMod
import Rust.GlazeSamplesRounds.Funs.SetupKeys
import Rust.Std.Extra.VecRemove
import Rust.Std.Extra.Zeroizing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting_samples

variable [X : Ext]

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::seed]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Request.seed
  (self : setup.Request) : Result (Array Std.U8 64#usize) := do
  let seed := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice self.key)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/engine-crs") s1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
  let (_, s3) ← glaze.draw.Draw.fill d s2
  ok (to_slice_mut_back s3)

/-- [glaze_lasting_samples::setup::cut]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.cut
  {M : Type} (wideModulusInst : wide.Modulus M) : Result Std.Usize := do
  let i ← wideModulusInst.CUT
  ok (UScalar.cast .Usize i)

/-- [glaze_lasting_samples::setup::ETA]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting_samples.setup.ETA : Std.Usize := 1#usize

/-- [glaze_lasting_samples::setup::DESIGN]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting_samples.setup.DESIGN : Array Std.U8 8#usize :=
  Array.make 8#usize [
    103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 115#u8, 115#u8
    ]

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::task]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Request.task_loop0.body
  (numbers : Array Std.Usize 16#usize) (iter : core.ops.range.Range Std.Usize)
  (record : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done record)
  | some i =>
    let i1 ← Array.index_usize numbers i
    let i2 ← lift (UScalar.cast .U16 i1)
    let a ← lift (core.num.U16.to_le_bytes i2)
    let s ← lift (Array.to_slice a)
    let record1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 record s
    ok (cont (iter1, record1))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::task]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Request.task_loop0
  (iter : core.ops.range.Range Std.Usize) (numbers : Array Std.Usize 16#usize)
  (record : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, record1) => setup.Request.task_loop0.body numbers iter1
      record1)
    (iter, record)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::task]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Request.task_loop1.body
  (chains : Array glaze_lasting.params.Chain 4#usize)
  (iter : core.ops.range.Range Std.Usize) (record : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done record)
  | some i =>
    let c ← Array.index_usize chains i
    let i1 ← lift (UScalar.cast .U8 c.draws)
    let record1 ← alloc.vec.Vec.push record i1
    let c1 ← Array.index_usize chains i
    let a := c1.extra
    let i2 ← Array.index_usize a 0#usize
    let a1 ← lift (core.num.U64.to_le_bytes i2)
    let s ← lift (Array.to_slice a1)
    let record2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 record1 s
    ok (cont (iter1, record2))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::task]: loop 1:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Request.task_loop1
  (iter : core.ops.range.Range Std.Usize) (record : alloc.vec.Vec Std.U8)
  (chains : Array glaze_lasting.params.Chain 4#usize) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, record1) => setup.Request.task_loop1.body chains iter1
      record1)
    (iter, record)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::task]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Request.task_loop2.body
  (iter : core.ops.range.Range Std.Usize) (signers : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.U8)) (alloc.vec.Vec Std.U8))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done signers)
  | some j =>
    let i ← lift (UScalar.cast .U8 j)
    let i1 ← i + 1#u8
    let signers1 ← alloc.vec.Vec.push signers i1
    ok (cont (iter1, signers1))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::task]: loop 2:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Request.task_loop2
  (iter : core.ops.range.Range Std.Usize) (signers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, signers1) => setup.Request.task_loop2.body iter1 signers1)
    (iter, signers)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::task]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Request.task
  (self : setup.Request) : Result moulin_mpc.task.Task := do
  let i ← lift (UScalar.cast .Usize glaze_lasting.zq.FOLD)
  let i1 ← lift (UScalar.cast .Usize params.TIE_BITS)
  let i2 ← lift (UScalar.cast .Usize params.DIFFERENCE_BITS)
  let i3 ← lift (UScalar.cast .Usize params.LONG_BITS)
  let i4 ←
    setup.cut moulin_core.field.Fp.Insts.Glaze_lasting_samplesWideModulus
  let i5 ← setup.cut glaze_lasting.zq.Zq.Insts.Glaze_lasting_samplesWideModulus
  let «name» := Array.repeat 64#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 16#usize [
        params.DEGREE, glaze_lasting.zq.BITS, i, setup.ETA, params.COLUMNS,
        params.TIE_LANES, i1, params.LIFT.draws, params.TIE.draws, params.BASE,
        params.CHUNK, params.STRIDE, i2, i3, i4, i5
        ]))
  let i6 := Slice.len s
  let record ←
    setup.Request.task_loop0 { start := 0#usize, «end» := i6 }
      (Array.make 16#usize [
        params.DEGREE, glaze_lasting.zq.BITS, i, setup.ETA, params.COLUMNS,
        params.TIE_LANES, i1, params.LIFT.draws, params.TIE.draws, params.BASE,
        params.CHUNK, params.STRIDE, i2, i3, i4, i5
        ]) (alloc.vec.Vec.new Std.U8)
  let i7 ← lift (IScalar.hcast .U64 setup.shape.SEVEN_WIDTHS)
  let a ← lift (core.num.U64.to_le_bytes i7)
  let s1 ← lift (Array.to_slice a)
  let record1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 record s1
  let i8 ← lift (IScalar.hcast .U64 params.MARGIN)
  let a1 ← lift (core.num.U64.to_le_bytes i8)
  let s2 ← lift (Array.to_slice a1)
  let record2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 record1 s2
  let c ← params.LEAF
  let c1 ← params.ERROR
  let c2 ← params.DITHER
  let s3 ← lift (Array.to_slice (Array.make 4#usize [ params.OWN, c, c1, c2 ]))
  let i9 := Slice.len s3
  let record3 ←
    setup.Request.task_loop1 { start := 0#usize, «end» := i9 } record2
      (Array.make 4#usize [ params.OWN, c, c1, c2 ])
  let i10 ← lift (UScalar.cast .U8 self.shape.threshold)
  let s4 ← lift (Array.to_slice (Array.make 1#usize [ i10 ]))
  let a2 ← params.Form.bytes self.shape.form
  let s5 ← lift (Array.to_slice a2)
  let s6 := alloc.vec.Vec.deref record3
  let s7 ← lift (Array.to_slice (Array.make 3#usize [ s4, s5, s6 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-samples/setup-task") s7
  let (s8, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
  let (_, s9) ← glaze.draw.Draw.fill d s8
  let name1 := to_slice_mut_back s9
  let signers ←
    setup.Request.task_loop2 { start := 0#usize, «end» := self.shape.parties }
      (alloc.vec.Vec.new Std.U8)
  ok
    {
      design := setup.DESIGN,
      kind := moulin_mpc.task.Kind.Batch,
      attempts := 0#u8,
      committee := self.key,
      signers,
      «name» := (some name1),
      resharing := none
    }

/-- [glaze_lasting_samples::setup::summed]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.summed
  (shape : setup.shape.Shape) (round : Std.Usize) (h : Std.Usize) :
  Result Std.Usize
  := do
  match round.val with
  | 10 =>
    let i ← setup.shape.Shape.handed shape h
    let v ← moulin_core.pack.Vector.values i
    moulin_core.pack.Vector.len v
  | 11 => let i ← setup.shape.Shape.sums shape
          glaze_lasting.zq.bytes i
  | _ => ok 0#usize

/-- Trait implementation: [glaze_lasting_samples::setup::{impl glaze_lasting_samples::setup::sealed::Sealed for moulin_mpc::engine::lattice::Lattice}]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lasting_samplesSetupSealedSealed
  : setup.sealed.Sealed moulin_mpc.engine.lattice.Lattice := {
}

/-- Trait implementation: [glaze_lasting_samples::setup::{impl glaze_lasting_samples::setup::Allowed for moulin_mpc::engine::lattice::Lattice}]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lasting_samplesSetupAllowed :
  setup.Allowed moulin_mpc.engine.lattice.Lattice := {
  moulin_mpcengineEngineInst :=
    moulin_mpc.engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine
  sealedSealedInst :=
    moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lasting_samplesSetupSealedSealed
}

/-- [glaze_lasting_samples::setup::{impl core::clone::Clone for glaze_lasting_samples::setup::Request}::clone]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Request.Insts.CoreCloneClone.clone
  (self : setup.Request) : Result setup.Request := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.key
  let s ← setup.shape.Shape.Insts.CoreCloneClone.clone self.shape
  ok { key := a, shape := s }

/-- Trait implementation: [glaze_lasting_samples::setup::{impl core::clone::Clone for glaze_lasting_samples::setup::Request}]
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[reducible]
def _root_.glaze_lasting_samples.setup.Request.Insts.CoreCloneClone : core.clone.Clone setup.Request := {
  clone := setup.Request.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::new]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Request.new
  (key : Array Std.U8 64#usize) (threshold : Std.Usize) (parties : Std.Usize)
  (form : params.Form) :
  Result (core.result.Result setup.Request glaze_lasting.error.Abort)
  := do
  let b : Bool ←
    if 2#usize <= threshold
    then
      if threshold <= parties
      then
        if 4#usize <= parties
        then ok (parties <= params.MOST_PARTIES)
        else ok false
      else ok false
    else ok false
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok { key, shape := { form, threshold, parties } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      setup.Request (core.convert.FromSame glaze_lasting.error.Abort) residual

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Request}::expand]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Request.expand
  (self : setup.Request) (crs : moulin_mpc.crs.Crs) :
  Result moulin_mpc.crs.Crs
  := do
  let a ← setup.Request.seed self
  let t ← setup.Request.task self
  let s := alloc.vec.Vec.deref t.signers
  let l ← setup.shape.Shape.layout self.shape
  moulin_mpc.crs.Crs.expand_for crs (some a) s l

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::send]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.send
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (round : Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let fields ←
    setup.shape.Shape.fields moulin_mpcengineEngineInst self.request.shape
      round l
  let r ← moulin_mpc.channel.Round.new fields data
  let (o, c) ← moulin_mpc.channel.Channel.send self.channel r
  let r1 ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    ok (core.result.Result.Ok val, { self with channel := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r2 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8)
        glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
    ok (r2, { self with channel := c })

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Party<E>}::start]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Party.start_loop.body
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    Std.Usize)) (alloc.vec.Vec Std.Usize))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done all)
  | some j => let all1 ← alloc.vec.Vec.push all j
              ok (cont (iter1, all1))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Party<E>}::start]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Party.start_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => setup.Party.start_loop.body iter1 all1)
    (iter, all)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Party<E>}::start]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Party.start
  {E : Type} (AllowedInst : setup.Allowed E) (crs : moulin_mpc.crs.Crs)
  (member1 : glaze_lasting.member.Member) (request : setup.Request)
  (task : Slice Std.U8) (count : Std.U64) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((setup.Party E) × (alloc.vec.Vec Std.U8))
    glaze_lasting.error.Abort)
  := do
  let expected ← setup.Request.task request
  let layout ← setup.shape.Shape.layout request.shape
  let r ← moulin_mpc.task.Task.is expected task
  let b ← core.result.Result.is_ok r
  let b1 : Bool ←
    if b
    then
      do
      let i ← params.MOST_SETUPS
      if count < i
      then
        let a ← glaze_lasting.member.Member.impl.key member1
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
          request.key
      else ok false
    else ok false
  let r1 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← glaze_lasting.member.Member.impl.threshold member1
    let b2 : Bool ←
      if i = request.shape.threshold
      then
        do
        let i1 ← glaze_lasting.member.Member.parties member1
        ok (i1 = request.shape.parties)
      else ok false
    let r2 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a ← setup.Request.seed request
      let s := alloc.vec.Vec.deref expected.signers
      let b3 ← moulin_mpc.crs.Crs.holds crs (some a) s layout
      let r3 ← glaze_lasting.error.check glaze_lasting.error.Abort.Task b3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s1 ← lift (Array.to_slice fresh)
        let b4 ← glaze_joined.keys.blank s1
        let r4 ←
          glaze_lasting.error.check glaze_lasting.error.Abort.Bytes (¬ b4)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let own ← glaze_lasting.member.Member.impl.party member1
          let a1 := Array.repeat 192#usize 0#u8
          let parts ←
            moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
              192#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) a1
          let a2 ← glaze_lasting.member.Member.pair member1 own
          let s2 ← lift (Array.to_slice a2)
          let i1 ← lift (UScalar.cast .U8 own)
          let s3 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
          let a3 ← lift (core.num.U64.to_le_bytes count)
          let s4 ← lift (Array.to_slice a3)
          let s5 ← lift (Array.to_slice fresh)
          let s6 ←
            lift (Array.to_slice (Array.make 5#usize [ s2, s3, task, s4, s5 ]))
          let d ← glaze.draw.Draw.new (Rust.toStr "glaze-samples/setup-start") s6
          let (a4, deref_mut_back) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 192#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) parts
          let (s7, index_mut_back) ←
            core.array.Array.index_mut (core.ops.index.IndexMutSlice
              (core.slice.index.SliceIndexRangeFullSlice Std.U8)) a4 ()
          let (_, s8) ← glaze.draw.Draw.fill d s7
          let a5 := Array.repeat 64#usize 0#u8
          let string ←
            moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
              64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) a5
          let a6 := Array.repeat 64#usize 0#u8
          let later ←
            moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
              64#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) a6
          let (a7, deref_mut_back1) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) string
          let (s9, to_slice_mut_back) ← lift (Array.to_slice_mut a7)
          let a8 := index_mut_back s8
          let parts1 := deref_mut_back a8
          let a9 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 192#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) parts1
          let s10 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) a9
              { start := 64#usize, «end» := 128#usize }
          let s11 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s9 s10
          let (a10, deref_mut_back2) ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) later
          let (s12, to_slice_mut_back1) ← lift (Array.to_slice_mut a10)
          let a11 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 192#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) parts1
          let s13 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) a11
              { start := 128#usize }
          let s14 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s12 s13
          let a12 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 192#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) parts1
          let s15 ←
            core.array.Array.index (core.ops.index.IndexSlice
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a12
              { «end» := 64#usize }
          let a13 := to_slice_mut_back s11
          let string1 := deref_mut_back1 a13
          let a14 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
              string1
          let coins ← moulin_mpc.coins.Coins.new s15 a14
          let nonce ← moulin_mpc.coins.Coins.nonce coins expected
          let a15 := to_slice_mut_back1 s14
          let later1 := deref_mut_back2 a15
          let all ←
            setup.Party.start_loop
              { start := 0#usize, «end» := request.shape.parties }
              (alloc.vec.Vec.new Std.Usize)
          let s16 := alloc.vec.Vec.deref all
          let keys ← glaze_lasting.pairs.Pairs.channel_keys member1 s16
          let r5 ← setup.Request.Insts.CoreCloneClone.clone request
          let a16 ← setup.Request.seed request
          let c ←
            moulin_mpc.channel.Channel.party expected 0#usize own keys (some
              a16)
          let s17 := alloc.vec.Vec.deref all
          let p ← glaze_lasting.pairs.Pairs.new member1 s17
          let a17 ← glaze_lasting.member.Member.pair member1 own
          let z ←
            zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a17
          let p1 ←
            moulin_mpc.prep.Prep.new AllowedInst.moulin_mpcengineEngineInst
              layout
          let t ← moulin_mpc.toss.Tosses.new 4#u8 2#usize
          let s18 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes)
              (alloc.vec.Vec.new moulin_core.field.Fp)
          let s19 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)
              (alloc.vec.Vec.new moulin_mpc.ring.int192.I192)
          let s20 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes)
              (alloc.vec.Vec.new glaze_lasting.zq.Zq)
          let mc ← moulin_mpc.check.MacCheck.idle
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ nonce ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let (r6, run) ←
            setup.Run.send AllowedInst.moulin_mpcengineEngineInst
              {
                request := r5,
                round := 0#usize,
                channel := c,
                pairs := p,
                own_key := z,
                coins,
                later := later1,
                draws := none,
                prep := p1,
                tosses := t,
                commitments := (alloc.vec.Vec.new Std.U8),
                made := none,
                kept := none,
                row := none,
                rest := s18,
                w := s19,
                share := s20,
                own := none,
                listed := (alloc.vec.Vec.new Std.U8),
                ends := (alloc.vec.Vec.new glaze_lasting.setup.transfers.Pair),
                proving := (alloc.vec.Vec.new (Option setup.keys.Side)),
                holding := (alloc.vec.Vec.new (Option setup.keys.Held)),
                provers := (alloc.vec.Vec.new samples.Toward),
                verifiers := (alloc.vec.Vec.new samples.On),
                first := none,
                lanes := (alloc.vec.Vec.new Std.I64),
                second := none,
                mac := mc
              } 0#usize ret
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val =>
            ok (core.result.Result.Ok ({ run := (some run) }, val))
          | core.ops.control_flow.ControlFlow.Break residual =>
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      glaze_lasting.error.Abort) residual

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::store]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Run.store_loop.body
  (shape : setup.shape.Shape) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec samples.Toward) (v1 : alloc.vec.Vec samples.On) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    samples.Toward) × (alloc.vec.Vec samples.On)) ((alloc.vec.Vec
    samples.Toward) × (alloc.vec.Vec samples.On) × setup.shape.Shape))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, shape))
  | some k =>
    let t ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        samples.Toward) v k
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) t.joined
    let i ← params.Form.keyed shape.form
    let s ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        glaze_lasting.zq.Zq) v2 { «end» := i }
    let v3 ←
      alloc.slice.Slice.to_vec glaze_lasting.zq.Zq.Insts.CoreCloneClone s
    let s1 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v3
    let (t1, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        samples.Toward) v k
    let o1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice samples.On) v1
        k
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) o1.joined
    let i1 ← params.Form.keyed shape.form
    let s2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
        glaze_lasting.zq.Zq) v4 { «end» := i1 }
    let v5 ←
      alloc.slice.Slice.to_vec glaze_lasting.zq.Zq.Insts.CoreCloneClone s2
    let s3 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) v5
    let (o2, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        samples.On) v1 k
    let v6 := index_mut_back1 { o2 with joined := s3 }
    let v7 := index_mut_back { t1 with joined := s1 }
    ok (cont (iter1, v7, v6))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::store]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Run.store_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec samples.Toward)
  (v1 : alloc.vec.Vec samples.On) (shape : setup.shape.Shape) :
  Result ((alloc.vec.Vec samples.Toward) × (alloc.vec.Vec samples.On) ×
    setup.shape.Shape)
  := do
  loop
    (fun (iter1, v2, v3) => setup.Run.store_loop.body shape iter1 v2 v3)
    (iter, v, v1)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::store]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.store
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result setup.Step glaze_lasting.error.Abort) ×
    (setup.Run E))
  := do
  let (r, mc) ← moulin_mpc.check.MacCheck.settle self.mac self.channel landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i := alloc.vec.Vec.len self.provers
    let (v, v1, shape1) ←
      setup.Run.store_loop { start := 0#usize, «end» := i } self.provers
        self.verifiers shape
    let s ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        glaze_lasting.zq.Zq)
    let (s1, s2) := core.mem.replace self.share s
    let (o, o1) := core.option.Option.take self.own
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (v2, v3) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault samples.Toward) v
      let (v4, v5) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault samples.On) v1
      let z ←
        zeroize.Zeroizing.Insts.CoreCloneClone.clone
          (Array.Insts.ZeroizeZeroize 32#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) (core.clone.CloneArray 32#usize
          core.clone.CloneU8) self.own_key
      ok (core.result.Result.Ok (setup.Step.Done
        {
          form := shape1.form,
          key := self.request.key,
          party := self.pairs.place,
          threshold := shape1.threshold,
          «name» := self.channel.digest,
          sid := self.channel.sid,
          share := s1,
          own := val.secret,
          provers := v2,
          verifiers := v4,
          own_key := z
        }),
        {
          self
            with
            share := s2, own := o1, provers := v3, verifiers := v5, mac := mc
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          setup.Step glaze_lasting.error.Abort.Insts.CoreConvertFromAbort
          residual
      ok (r2,
        {
          self
            with
            share := s2, own := o1, provers := v, verifiers := v1, mac := mc
        })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        setup.Step glaze_lasting.error.Abort.Insts.CoreConvertFromAbort
        residual
    ok (r1, { self with mac := mc })

/-- [glaze_lasting_samples::setup::residues]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.residues_loop.body
  (landed : moulin_mpc.channel.Landed) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.zq.Zq)) (core.result.Result (alloc.vec.Vec
    glaze_lasting.zq.Zq) glaze_lasting.error.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some j =>
    let s ← moulin_mpc.channel.Landed.entry landed 1#usize j
    let o1 ← glaze_lasting.zq.unpack s 1#usize
    let r ← core.option.Option.ok_or o1 glaze_lasting.error.Abort.Form
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let z ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          glaze_lasting.zq.Zq) val 0#usize
      let out1 ← alloc.vec.Vec.push out z
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec glaze_lasting.zq.Zq) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (done r1)

/-- [glaze_lasting_samples::setup::residues]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.residues_loop
  (iter : core.ops.range.Range Std.Usize) (landed : moulin_mpc.channel.Landed)
  (out : alloc.vec.Vec glaze_lasting.zq.Zq) :
  Result (core.result.Result (alloc.vec.Vec glaze_lasting.zq.Zq)
    glaze_lasting.error.Abort)
  := do
  loop
    (fun (iter1, out1) => setup.residues_loop.body landed iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::residues]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.residues
  (landed : moulin_mpc.channel.Landed) (parties : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec glaze_lasting.zq.Zq)
    glaze_lasting.error.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity glaze_lasting.zq.Zq parties
  setup.residues_loop { start := 0#usize, «end» := parties } landed out

/-- [glaze_lasting_samples::setup::one]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.one
  (x : glaze_lasting.zq.Zq) :
  Result (zeroize.Zeroizing (alloc.vec.Vec Std.U8))
  := do
  let v := alloc.vec.Vec.with_capacity Std.U8 64#usize
  let out ←
    zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
  let z ←
    zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 1#usize
      (zeroize.Zeroize.Blanket
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes))
      (Array.make 1#usize [ x ])
  let a ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref (Array.Insts.ZeroizeZeroize
      1#usize (zeroize.Zeroize.Blanket
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes)) z
  let s ←
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFullSlice glaze_lasting.zq.Zq)) a ()
  let (v1, deref_mut_back) ←
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
      U8.Insts.ZeroizeDefaultIsZeroes)) out
  let v2 ← glaze_lasting.zq.pack s v1
  ok (deref_mut_back v2)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::tied]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Run.tied_loop.body
  (p : glaze_lasting.pairs.Pairs) (v : alloc.vec.Vec samples.On)
  (second : setup.tie.Second) (rho : alloc.vec.Vec glaze_lasting.zq.Zq)
  (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) (glaze_lasting.pairs.Pairs ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, sums))
  | some k =>
    let j ← setup.tie.partner p.place k
    let on ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice samples.On) v
        k
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) on.joined
    let s := alloc.vec.Vec.deref v1
    let z ← setup.tie.Second.sum second j s
    let v2 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        I32.Insts.ZeroizeDefaultIsZeroes) on.digits
    let s1 := alloc.vec.Vec.deref v2
    let z1 ← samples.digit_q s1
    let z2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.zq.Zq) rho j
    let z3 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithMulZqZq.mul z1 z2
    let z4 ← glaze_lasting.zq.Zq.Insts.CoreOpsArithSubZqZq.sub z z3
    let z5 ← setup.one z4
    let sums1 ← alloc.vec.Vec.push sums z5
    ok (cont (iter1, sums1))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::tied]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Run.tied_loop
  (iter : core.ops.range.Range Std.Usize) (p : glaze_lasting.pairs.Pairs)
  (v : alloc.vec.Vec samples.On) (second : setup.tie.Second)
  (rho : alloc.vec.Vec glaze_lasting.zq.Zq)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (glaze_lasting.pairs.Pairs × (alloc.vec.Vec (zeroize.Zeroizing
    (alloc.vec.Vec Std.U8))))
  := do
  loop
    (fun (iter1, sums1) => setup.Run.tied_loop.body p v second rho iter1 sums1)
    (iter, sums)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::tied]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.tied
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let (o, o1) := core.option.Option.take self.second
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← setup.residues landed shape.parties
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← lift (UScalar.cast .U8 setup.shape.TIED)
      let s ← moulin_mpc.channel.Landed.impl.private landed 2#usize
      let r2 ← setup.tie.tagged self.pairs i before s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let sums :=
          alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec
            Std.U8)) shape.parties
        let i1 := alloc.vec.Vec.len self.verifiers
        let (p, sums1) ←
          setup.Run.tied_loop { start := 0#usize, «end» := i1 } self.pairs
            self.verifiers val val1 sums
        let s1 ← moulin_mpc.channel.Landed.impl.private landed 2#usize
        let s2 ← moulin_mpc.channel.Landed.impl.common landed 1#usize
        let r3 ← setup.tie.test p before s1 s2 sums1
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s3 := alloc.vec.Vec.deref val1
          let s4 := alloc.vec.Vec.deref self.lanes
          let r4 ← setup.tie.Second.ties val s3 s4
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let s5 ←
              lift (Array.to_slice (Std.Array.empty moulin_mpc.wire.Field))
            let (r5, mc) ←
              moulin_mpc.check.MacCheck.impl.open self.mac landed s5
            setup.Run.send moulin_mpcengineEngineInst
              { self with pairs := p, second := o1, mac := mc }
              setup.shape.LAST r5.data
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                glaze_lasting.error.Abort) residual
            ok (r5, { self with pairs := p, second := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
          ok (r4, { self with pairs := p, second := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, { self with second := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, { self with second := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8)
        glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with second := o1 })

/-- [glaze_lasting_samples::setup::on_tags]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.on_tags_loop.body
  (second : setup.tie.Second) (place : Std.Usize)
  (provers : Slice samples.Toward) (iter : core.ops.range.Range Std.Usize)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let t ← Slice.index_usize provers k
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) t.joined
    let s := alloc.vec.Vec.deref v
    let z ← setup.tie.Second.sum second place s
    let z1 ← setup.one z
    let sums1 ← alloc.vec.Vec.push sums z1
    ok (cont (iter1, sums1))

/-- [glaze_lasting_samples::setup::on_tags]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.on_tags_loop
  (iter : core.ops.range.Range Std.Usize) (second : setup.tie.Second)
  (place : Std.Usize) (provers : Slice samples.Toward)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, sums1) => setup.on_tags_loop.body second place provers iter1
      sums1)
    (iter, sums)

/-- [glaze_lasting_samples::setup::on_tags]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.on_tags
  (second : setup.tie.Second) (place : Std.Usize)
  (provers : Slice samples.Toward) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  let i := Slice.len provers
  let sums :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) i
  let i1 := Slice.len provers
  setup.on_tags_loop { start := 0#usize, «end» := i1 } second place provers
    sums

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::tie]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.tie
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let r ← moulin_mpc.toss.Tosses.open self.tosses self.channel landed 5#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (o, o1) := core.option.Option.take self.first
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let s := alloc.vec.Vec.deref self.pairs.set
      let a ← moulin_mpc.toss.Coin.impl.sum val
      let second ← setup.tie.Second.new shape val1 s self.channel.digest a
      let o2 ← core.option.Option.as_ref self.own
      let r2 ← moulin_mpc.error.due o2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let v ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) val2.values
        let s1 := alloc.vec.Vec.deref v
        let z ← setup.tie.Second.sum second self.pairs.place s1
        let z1 ← ct.open glaze_lasting.zq.Zq.Insts.CoreMarkerCopy z
        let z2 ← setup.one z1
        let v1 ←
          zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
            (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
            U8.Insts.ZeroizeDefaultIsZeroes)) z2
        let s2 := alloc.vec.Vec.deref v1
        let listed ← alloc.slice.Slice.to_vec core.clone.CloneU8 s2
        let s3 := alloc.vec.Vec.deref self.provers
        let sums ← setup.on_tags second self.pairs.place s3
        let (o3, o4) := core.option.Option.take self.row
        let r3 ← moulin_mpc.error.due o3
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s4 := alloc.vec.Vec.deref self.lanes
          let element ← setup.tie.Second.element second val1 val3 s4
          let y ←
            lift (Std.Array.to_slice
              (Array.make 1#usize [
                 (element, alloc.vec.Vec.new moulin_core.field.Fp)
                 ] : Array (moulin_mpc.mac.Opening × (alloc.vec.Vec
              moulin_core.field.Fp)) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let r4 ←
            moulin_mpc.check.MacCheck.commit self.channel self.coins
              (Array.make 2#usize [
                moulin_mpc.labels.Echo.KeyCommit,
                moulin_mpc.labels.Echo.KeyOpen
                ]) ret
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (mac, round) := val4
            let i ← lift (UScalar.cast .U8 setup.shape.TIED)
            let s5 := alloc.vec.Vec.deref listed
            let hashes ←
              setup.tie.hashes self.pairs i self.channel.digest s5 sums
            let (v2, _) ← alloc.vec.Vec.remove Global round.data 0#usize
            let y1 ←
              lift (Std.Array.to_slice
                (Array.make 3#usize [ v2, listed, hashes ] : Array
                (alloc.vec.Vec Std.U8) 3#usize))
            let ret1 := alloc.slice.Slice.into_vec y1
            setup.Run.send moulin_mpcengineEngineInst
              { self with row := o4, first := o1, second := (some second), mac
              } setup.shape.TIED ret1
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8)
                glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
            ok (r5, { self with row := o4, first := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8)
              glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
          ok (r4, { self with row := o4, first := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8)
            glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
        ok (r3, { self with first := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8)
          glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      ok (r2, { self with first := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8)
        glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::shrink]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.shrink_loop.body
  (first : setup.tie.First) (place : Std.Usize)
  (opened : Slice setup.tie.Opened) (iter : core.ops.range.Range Std.Usize)
  (holding : Slice (Option setup.keys.Held))
  (verifiers : alloc.vec.Vec samples.On)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    setup.keys.Held)) × (alloc.vec.Vec samples.On) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) ((core.result.Result
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
    glaze_lasting.error.Abort) × (Slice (Option setup.keys.Held)) ×
    (alloc.vec.Vec samples.On)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok sums, holding, verifiers))
  | some k =>
    let (o1, index_mut_back) ← Slice.index_mut_usize holding k
    let (o2, o3) := core.option.Option.take o1
    let r ← moulin_mpc.error.due o2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i ← setup.tie.partner place k
      let o4 ← Slice.index_usize opened i
      let z ← setup.tie.First.expected first val o4
      let sums1 ← alloc.vec.Vec.push sums z
      let joined ← samples.join_q val.keys.table
      let verifiers1 ←
        alloc.vec.Vec.push verifiers
          ({ digits := val.digits, long := val.keys.long, joined } :
          samples.On)
      let s := index_mut_back o3
      ok (cont (iter1, s, verifiers1, sums1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
          glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      let holding1 := index_mut_back o3
      ok (done (r1, holding1, verifiers))

/-- [glaze_lasting_samples::setup::shrink]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.shrink_loop
  (iter : core.ops.range.Range Std.Usize) (first : setup.tie.First)
  (place : Std.Usize) (opened : Slice setup.tie.Opened)
  (holding : Slice (Option setup.keys.Held))
  (verifiers : alloc.vec.Vec samples.On)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) glaze_lasting.error.Abort) × (Slice (Option setup.keys.Held)) ×
    (alloc.vec.Vec samples.On))
  := do
  loop
    (fun (iter1, holding1, verifiers1, sums1) => setup.shrink_loop.body first
      place opened iter1 holding1 verifiers1 sums1)
    (iter, holding, verifiers, sums)

/-- [glaze_lasting_samples::setup::shrink]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.shrink
  (first : setup.tie.First) (place : Std.Usize)
  (opened : Slice setup.tie.Opened) (holding : Slice (Option setup.keys.Held))
  (verifiers : alloc.vec.Vec samples.On) :
  Result ((core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) glaze_lasting.error.Abort) × (Slice (Option setup.keys.Held)) ×
    (alloc.vec.Vec samples.On))
  := do
  let i := Slice.len holding
  let sums :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) i
  let i1 := Slice.len holding
  setup.shrink_loop { start := 0#usize, «end» := i1 } first place opened
    holding verifiers sums

/-- [glaze_lasting_samples::setup::openings]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.openings_loop.body
  (landed : moulin_mpc.channel.Landed) (iter : core.ops.range.Range Std.Usize)
  (out : alloc.vec.Vec setup.tie.Opened) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    setup.tie.Opened)) (core.result.Result (alloc.vec.Vec setup.tie.Opened)
    glaze_lasting.error.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok out))
  | some j =>
    let s ← moulin_mpc.channel.Landed.entry landed 0#usize j
    let o1 ← setup.tie.Opened.read s
    let r ← core.option.Option.ok_or o1 glaze_lasting.error.Abort.Form
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      ok (cont (iter1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec setup.tie.Opened) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (done r1)

/-- [glaze_lasting_samples::setup::openings]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.openings_loop
  (iter : core.ops.range.Range Std.Usize) (landed : moulin_mpc.channel.Landed)
  (out : alloc.vec.Vec setup.tie.Opened) :
  Result (core.result.Result (alloc.vec.Vec setup.tie.Opened)
    glaze_lasting.error.Abort)
  := do
  loop
    (fun (iter1, out1) => setup.openings_loop.body landed iter1 out1)
    (iter, out)

/-- [glaze_lasting_samples::setup::openings]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.openings
  (landed : moulin_mpc.channel.Landed) (parties : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec setup.tie.Opened)
    glaze_lasting.error.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity setup.tie.Opened parties
  setup.openings_loop { start := 0#usize, «end» := parties } landed out

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::claimed]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.claimed
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let o ← core.option.Option.as_ref self.first
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let r1 ← setup.openings landed shape.parties
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i ← lift (UScalar.cast .U8 setup.shape.CLAIMS)
      let s ← moulin_mpc.channel.Landed.impl.private landed 2#usize
      let r2 ← setup.tie.tagged self.pairs i before s
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i1 ← shape.parties - 1#usize
        let v ← alloc.vec.Vec.reserve_exact Global self.verifiers i1
        let s1 := alloc.vec.Vec.deref val1
        let (s2, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.holding)
        let (r3, s3, v1) ← setup.shrink val self.pairs.place s1 s2 v
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let s4 ← moulin_mpc.channel.Landed.impl.private landed 2#usize
          let s5 ← moulin_mpc.channel.Landed.impl.common landed 0#usize
          let r4 ← setup.tie.test self.pairs before s4 s5 val2
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v2 ← moulin_mpc.channel.Landed.forms landed 1#usize
            let v3 ←
              alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
                moulin_core.pack.Vector) v2 0#usize
            let s6 ← moulin_mpc.channel.Landed.impl.common landed 1#usize
            let v4 ← moulin_core.pack.Vector.read_words v3 s6
            let s7 := alloc.vec.Vec.deref v4
            let r5 ← setup.tie.lanes shape s7
            let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
            match cf5 with
            | core.ops.control_flow.ControlFlow.Continue val3 =>
              let v5 := deref_mut_back s3
              let v6 ← moulin_mpc.toss.Tosses.opening self.tosses 5#u8
              let y ←
                lift (Std.Array.to_slice (Array.make 1#usize [ v6 ] : Array
                  (alloc.vec.Vec Std.U8) 1#usize))
              let ret := alloc.slice.Slice.into_vec y
              setup.Run.send moulin_mpcengineEngineInst
                { self with holding := v5, verifiers := v1, lanes := val3 }
                setup.shape.TOSS_B ret
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r6 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  glaze_lasting.error.Abort) residual
              let v5 := deref_mut_back s3
              ok (r6, { self with holding := v5, verifiers := v1 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r5 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame
                glaze_lasting.error.Abort) residual
            let v2 := deref_mut_back s3
            ok (r5, { self with holding := v2, verifiers := v1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
          let v2 := deref_mut_back s3
          ok (r4, { self with holding := v2, verifiers := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8)
        glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::shorten]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.shorten_loop.body
  (first : setup.tie.First) (iter : core.ops.range.Range Std.Usize)
  (proving : Slice (Option setup.keys.Side))
  (provers : alloc.vec.Vec samples.Toward)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (Slice (Option
    setup.keys.Side)) × (alloc.vec.Vec samples.Toward) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) ((core.result.Result
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
    glaze_lasting.error.Abort) × (Slice (Option setup.keys.Side)) ×
    (alloc.vec.Vec samples.Toward)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (core.result.Result.Ok sums, proving, provers))
  | some k =>
    let (o1, index_mut_back) ← Slice.index_mut_usize proving k
    let (o2, o3) := core.option.Option.take o1
    let r ← moulin_mpc.error.due o2
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let z ← setup.tie.First.sums first val
      let sums1 ← alloc.vec.Vec.push sums z
      let s ← samples.join_q val.table
      let provers1 ←
        alloc.vec.Vec.push provers ({ long := val.long, joined := s } :
          samples.Toward)
      let s1 := index_mut_back o3
      ok (cont (iter1, s1, provers1, sums1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
          glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      let proving1 := index_mut_back o3
      ok (done (r1, proving1, provers))

/-- [glaze_lasting_samples::setup::shorten]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.shorten_loop
  (iter : core.ops.range.Range Std.Usize) (first : setup.tie.First)
  (proving : Slice (Option setup.keys.Side))
  (provers : alloc.vec.Vec samples.Toward)
  (sums : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result ((core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) glaze_lasting.error.Abort) × (Slice (Option setup.keys.Side)) ×
    (alloc.vec.Vec samples.Toward))
  := do
  loop
    (fun (iter1, proving1, provers1, sums1) => setup.shorten_loop.body first
      iter1 proving1 provers1 sums1)
    (iter, proving, provers, sums)

/-- [glaze_lasting_samples::setup::shorten]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.shorten
  (first : setup.tie.First) (proving : Slice (Option setup.keys.Side))
  (provers : alloc.vec.Vec samples.Toward) :
  Result ((core.result.Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec
    Std.U8))) glaze_lasting.error.Abort) × (Slice (Option setup.keys.Side)) ×
    (alloc.vec.Vec samples.Toward))
  := do
  let i := Slice.len proving
  let sums :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) i
  let i1 := Slice.len proving
  setup.shorten_loop { start := 0#usize, «end» := i1 } first proving provers
    sums

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::claim]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.claim
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let r ← moulin_mpc.toss.Tosses.open self.tosses self.channel landed 4#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← moulin_mpc.toss.Coin.impl.sum val
    let first ← setup.tie.First.new shape self.channel.digest a
    let o ← core.option.Option.as_ref self.own
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let o1 ← setup.tie.First.open first val1
      let listed ← setup.tie.Opened.write o1
      let i ← shape.parties - 1#usize
      let v ← alloc.vec.Vec.reserve_exact Global self.provers i
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.proving)
      let (r2, s1, v1) ← setup.shorten first s v
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let o2 ← core.option.Option.as_ref self.own
        let r3 ← moulin_mpc.error.due o2
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let n ← params.Form.keyed shape.form
          let v2 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) val3.values
          let tied ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
              glaze_lasting.zq.Zq) v2 { «end» := n }
          let v3 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) val3.values
          let i1 ← n + params.TIE_LANES
          let y ←
            alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice
              glaze_lasting.zq.Zq) v3 { start := n, «end» := i1 }
          let s2 ←
            setup.tie.First.claims first self.pairs self.channel.digest tied y
          let v4 ←
            moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s2
          let s3 := alloc.vec.Vec.deref v4
          let claims ← glaze_lasting.zq.pack s3 (alloc.vec.Vec.new Std.U8)
          let i2 ← lift (UScalar.cast .U8 setup.shape.CLAIMS)
          let s4 := alloc.vec.Vec.deref listed
          let hashes ←
            setup.tie.hashes self.pairs i2 self.channel.digest s4 val2
          let v5 := deref_mut_back s1
          let y1 ←
            lift (Std.Array.to_slice
              (Array.make 3#usize [ listed, claims, hashes ] : Array
              (alloc.vec.Vec Std.U8) 3#usize))
          let ret := alloc.slice.Slice.into_vec y1
          setup.Run.send moulin_mpcengineEngineInst
            { self with proving := v5, provers := v1, first := (some first) }
            setup.shape.CLAIMS ret
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8)
              glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
          let v2 := deref_mut_back s1
          ok (r4, { self with proving := v2, provers := v1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        let v2 := deref_mut_back s1
        ok (r3, { self with proving := v2, provers := v1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8)
          glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8)
        glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::toward]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.toward
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape) (k : Std.Usize)
  (round : Std.Usize) (turn : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let o ← core.option.Option.as_ref self.draws
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let j ← setup.tie.partner self.pairs.place k
    let size ← setup.shape.Shape.linked shape round self.pairs.place j
    let v := alloc.vec.Vec.with_capacity Std.U8 size
    let inner1 ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) inner1
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.setup.transfers.Pair) self.ends k
    let i ← round - setup.shape.DEAL
    let (r1, p1) ← glaze_lasting.setup.transfers.Pair.turn p i val turn
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let z ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) val1
      let v2 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s := alloc.vec.Vec.deref v2
      let v3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v1 s
      let b ← setup.shape.Shape.proves shape round self.pairs.place j
      if b
      then
        let v4 := index_mut_back p1
        let (p2, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            glaze_lasting.setup.transfers.Pair) v4 k
        let (o1, p3) ← glaze_lasting.setup.transfers.Pair.impl.sending p2
        let r2 ← moulin_mpc.error.due o1
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let o2 ← core.option.Option.as_ref self.own
          let r3 ← moulin_mpc.error.due o2
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val3 =>
            let v5 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                U8.Insts.ZeroizeDefaultIsZeroes) val2
            let s1 := alloc.vec.Vec.deref v5
            let inner2 := deref_mut_back v3
            let (v6, deref_mut_back1) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) inner2
            let (r4, v7) ←
              setup.keys.Own.commit val3 shape self.channel.sid val
                (Array.make 2#usize [ self.pairs.place, j ]) s1 v6
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue val4 =>
              let (side, counters) := val4
              let bytes ←
                samples.Counters.write counters (alloc.vec.Vec.new Std.U8)
              let i1 := alloc.vec.Vec.len bytes
              let i2 ← size + i1
              let v8 := alloc.vec.Vec.with_capacity Std.U8 i2
              let all ←
                zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
                  (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v8
              let (v9, deref_mut_back2) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) all
              let inner3 := deref_mut_back1 v7
              let v10 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) inner3
              let s2 := alloc.vec.Vec.deref v10
              let v11 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v9 s2
              let all1 := deref_mut_back2 v11
              let (v12, deref_mut_back3) ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) all1
              let s3 := alloc.vec.Vec.deref bytes
              let v13 ←
                alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v12 s3
              let all2 := deref_mut_back3 v13
              let v14 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) all2
              let i3 := alloc.vec.Vec.len v14
              let v15 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) inner3
              let i4 := alloc.vec.Vec.len v15
              let length ← i3 - i4
              let i5 ← lift (UScalar.cast .Usize core.num.U16.MAX)
              let r5 ←
                glaze_lasting.error.check glaze_lasting.error.Abort.Nobody
                  (length <= i5)
              let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
              match cf5 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let i6 ← lift (UScalar.cast .U16 length)
                let a ← lift (core.num.U16.to_le_bytes i6)
                let s4 ← lift (Array.to_slice a)
                let out ←
                  alloc.vec.Vec.extend_from_slice core.clone.CloneU8
                    (alloc.vec.Vec.new Std.U8) s4
                let (_, index_mut_back2) ←
                  alloc.vec.Vec.index_mut
                    (core.slice.index.SliceIndexUsizeSlice (Option
                    setup.keys.Side)) self.proving k
                if size > 0#usize
                then
                  let i7 ← lift (UScalar.cast .U8 round)
                  let v16 ←
                    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                      (alloc.vec.Vec.Insts.ZeroizeZeroize
                      (zeroize.Zeroize.Blanket
                      U8.Insts.ZeroizeDefaultIsZeroes)) all2
                  let s5 := alloc.vec.Vec.deref v16
                  let sealed ←
                    glaze_lasting.setup.links.seal self.pairs self.channel.sid
                      self.channel.digest j i7 s5
                  let s6 := alloc.vec.Vec.deref sealed
                  let out1 ←
                    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s6
                  let v17 := index_mut_back1 p3
                  let v18 := index_mut_back2 (some side)
                  ok (core.result.Result.Ok out1,
                    { self with ends := v17, proving := v18 })
                else
                  let v16 := index_mut_back1 p3
                  let v17 := index_mut_back2 (some side)
                  ok (core.result.Result.Ok out,
                    { self with ends := v16, proving := v17 })
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r6 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    (alloc.vec.Vec Std.U8) (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                let v16 := index_mut_back1 p3
                ok (r6, { self with ends := v16 })
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r5 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame
                  glaze_lasting.error.Abort) residual
              let v8 := index_mut_back1 p3
              ok (r5, { self with ends := v8 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8)
                glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
            let v5 := index_mut_back1 p3
            ok (r4, { self with ends := v5 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8)
              glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
          let v5 := index_mut_back1 p3
          ok (r3, { self with ends := v5 })
      else
        if size > 0#usize
        then
          let i1 ← lift (UScalar.cast .U8 round)
          let inner2 := deref_mut_back v3
          let v4 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) inner2
          let s1 := alloc.vec.Vec.deref v4
          let sealed ←
            glaze_lasting.setup.links.seal self.pairs self.channel.sid
              self.channel.digest j i1 s1
          let s2 := alloc.vec.Vec.deref sealed
          let out ←
            alloc.vec.Vec.extend_from_slice core.clone.CloneU8
              (alloc.vec.Vec.new Std.U8) s2
          let v5 := index_mut_back p1
          ok (core.result.Result.Ok out, { self with ends := v5 })
        else
          let v4 := index_mut_back p1
          ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
            { self with ends := v4 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      let v2 := index_mut_back p1
      ok (r2, { self with ends := v2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8)
        glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::answer]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.answer
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape) (k : Std.Usize)
  (inner1 : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit glaze_lasting.error.Abort) × (setup.Run E) ×
    (alloc.vec.Vec Std.U8))
  := do
  let j ← setup.tie.partner self.pairs.place k
  let b ← setup.shape.Shape.grows shape j self.pairs.place
  let cut ← setup.shape.Shape.turn shape self.round b
  let b1 ← setup.shape.Shape.proves shape self.round j self.pairs.place
  if b1
  then
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        glaze_lasting.setup.transfers.Pair) self.ends k
    let (o, p1) ← glaze_lasting.setup.transfers.Pair.impl.receiving p
    let r ← moulin_mpc.error.due o
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i := alloc.vec.Vec.len self.listed
      let size ← i / shape.parties
      let (choices, strings) := val
      let i1 ← size * j
      let i2 ← j + 1#usize
      let i3 ← size * i2
      let listed ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)
          self.listed { start := i1, «end» := i3 }
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) choices
      let s := alloc.vec.Vec.deref v
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) strings
      let s1 := alloc.vec.Vec.deref v1
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) inner1
          { start := cut }
      let r1 ←
        setup.keys.hold shape self.channel.sid
          (Array.make 2#usize [ j, self.pairs.place ]) s s1 s2 listed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option setup.keys.Held)) self.holding k
        let i4 ← self.round + 1#usize
        if i4 < setup.shape.TOSS
        then
          let v2 := index_mut_back p1
          let v3 := index_mut_back1 (some val1)
          let i5 ← self.round + 1#usize
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) inner1
              { «end» := cut }
          let (r2, self1) ←
            setup.Run.toward moulin_mpcengineEngineInst
              { self with ends := v2, holding := v3 } shape k i5 s3
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val2 =>
            let s4 := alloc.vec.Vec.deref val2
            let out1 ←
              alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s4
            ok (core.result.Result.Ok (), self1, out1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
            ok (r3, self1, out)
        else
          let v2 := index_mut_back p1
          let v3 := index_mut_back1 (some val1)
          ok (core.result.Result.Ok (),
            { self with ends := v2, holding := v3 }, out)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
        let v2 := index_mut_back p1
        ok (r2, { self with ends := v2 }, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      let v := index_mut_back p1
      ok (r1, { self with ends := v }, out)
  else
    let i ← self.round + 1#usize
    if i < setup.shape.TOSS
    then
      let i1 ← self.round + 1#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) inner1
          { «end» := cut }
      let (r, self1) ←
        setup.Run.toward moulin_mpcengineEngineInst self shape k i1 s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref val
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
        ok (core.result.Result.Ok (), self1, out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame glaze_lasting.error.Abort) residual
        ok (r1, self1, out)
    else ok (core.result.Result.Ok (), self, out)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::list]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.list
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape) (sums : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let (v, deref_mut_back) ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.share
  let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
  let (r, s1) ← setup.share.dealt shape s sums
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let o ← core.option.Option.as_ref self.draws
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let o1 ← core.option.Option.as_ref self.row
      let r2 ← moulin_mpc.error.due o1
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let v1 := deref_mut_back1 s1
        let s2 := deref_mut_back v1
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            glaze_lasting.zq.Zq.Insts.ZeroizeDefaultIsZeroes) s2
        let i ← params.Form.keyed shape.form
        let tied ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            glaze_lasting.zq.Zq) v2 { «end» := i }
        let values ←
          setup.keys.values self.pairs val self.channel.digest tied val1
        let (own, listed) ←
          setup.keys.Own.new shape self.channel.sid self.pairs.place val values
        let y ←
          lift (Std.Array.to_slice (Array.make 1#usize [ listed ] : Array
            (alloc.vec.Vec Std.U8) 1#usize))
        let ret := alloc.slice.Slice.into_vec y
        setup.Run.send moulin_mpcengineEngineInst
          { self with share := s2, own := (some own) } setup.shape.LISTS ret
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8)
            glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
        let v1 := deref_mut_back1 s1
        let s2 := deref_mut_back v1
        ok (r3, { self with share := s2 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8)
          glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      let v1 := deref_mut_back1 s1
      let s2 := deref_mut_back v1
      ok (r2, { self with share := s2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    let v1 := deref_mut_back1 s1
    let s2 := deref_mut_back v1
    ok (r1, { self with share := s2 })

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::linked]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Run.linked_loop0.body
  (round : Std.Usize) (sid : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.Usize) (own : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (before : Array Std.U8 64#usize) (reply : Slice Std.U8)
  (spans : Slice (Std.Usize × Std.Usize))
  (iter : core.ops.range.Range Std.Usize)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some k =>
    let (i, _) ← Slice.index_usize spans k
    let (_, i1) ← Slice.index_usize spans k
    let bytes ←
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice
        Std.U8) reply { start := i, «end» := i1 }
    let b ← core.slice.Slice.is_empty bytes
    if b
    then
      let z1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          (alloc.vec.Vec.new Std.U8)
      let opened1 ← alloc.vec.Vec.push opened z1
      ok (cont (iter1, opened1))
    else
      let i2 ← setup.tie.partner own k
      let i3 ← lift (UScalar.cast .U8 round)
      let o1 ←
        glaze_lasting.setup.links.open { set := v, place := own, keys := z }
          sid before i2 i3 bytes
      match o1 with
      | none => ok (cont (iter1, opened))
      | some inner1 =>
        let opened1 ← alloc.vec.Vec.push opened inner1
        ok (cont (iter1, opened1))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::linked]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Run.linked_loop0
  (iter : core.ops.range.Range Std.Usize) (round : Std.Usize)
  (sid : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize) (own : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (before : Array Std.U8 64#usize) (reply : Slice Std.U8)
  (spans : Slice (Std.Usize × Std.Usize))
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, opened1) => setup.Run.linked_loop0.body round sid v own z
      before reply spans iter1 opened1)
    (iter, opened)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::linked]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Run.linked_loop1.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (shape : setup.shape.Shape)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (out : alloc.vec.Vec Std.U8)
  (passed : core.result.Result Unit glaze_lasting.error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (setup.Run E) ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    glaze_lasting.error.Abort)) ((setup.Run E) × (alloc.vec.Vec Std.U8) ×
    (core.result.Result Unit glaze_lasting.error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out, passed))
  | some k =>
    let b ← core.result.Result.is_ok passed
    if b
    then
      let z ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) opened k
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s := alloc.vec.Vec.deref v
      let (passed1, self1, out1) ←
        setup.Run.answer moulin_mpcengineEngineInst self shape k s out
      ok (cont (iter1, self1, out1, passed1))
    else ok (cont (iter1, self, out, passed))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::linked]: loop 1:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Run.linked_loop1
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (shape : setup.shape.Shape)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8)
  (passed : core.result.Result Unit glaze_lasting.error.Abort) :
  Result ((setup.Run E) × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    glaze_lasting.error.Abort))
  := do
  loop
    (fun (iter1, self1, out1, passed1) => setup.Run.linked_loop1.body
      moulin_mpcengineEngineInst shape opened iter1 self1 out1 passed1)
    (iter, self, out, passed)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::linked]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Run.linked_loop2.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (shape : setup.shape.Shape)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (out : alloc.vec.Vec Std.U8)
  (passed : core.result.Result Unit glaze_lasting.error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (setup.Run E) ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    glaze_lasting.error.Abort)) ((setup.Run E) × (alloc.vec.Vec Std.U8) ×
    (core.result.Result Unit glaze_lasting.error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, out, passed))
  | some k =>
    let b ← core.result.Result.is_ok passed
    if b
    then
      let z ←
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
          (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) opened k
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) z
      let s := alloc.vec.Vec.deref v
      let (passed1, self1, out1) ←
        setup.Run.answer moulin_mpcengineEngineInst self shape k s out
      ok (cont (iter1, self1, out1, passed1))
    else ok (cont (iter1, self, out, passed))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::linked]: loop 2:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Run.linked_loop2
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (shape : setup.shape.Shape)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8)
  (passed : core.result.Result Unit glaze_lasting.error.Abort) :
  Result ((setup.Run E) × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    glaze_lasting.error.Abort))
  := do
  loop
    (fun (iter1, self1, out1, passed1) => setup.Run.linked_loop2.body
      moulin_mpcengineEngineInst shape opened iter1 self1 out1 passed1)
    (iter, self, out, passed)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::linked]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.linked
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (before : Array Std.U8 64#usize) (reply : Slice Std.U8)
  (spans : Slice (Std.Usize × Std.Usize)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let i := Slice.len spans
  let opened :=
    alloc.vec.Vec.with_capacity (zeroize.Zeroizing (alloc.vec.Vec Std.U8)) i
  let i1 := Slice.len spans
  let opened1 ←
    setup.Run.linked_loop0 { start := 0#usize, «end» := i1 } self.round
      self.channel.sid self.pairs.set self.pairs.place self.pairs.keys before
      reply spans opened
  let i2 := alloc.vec.Vec.len opened1
  let i3 := Slice.len spans
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Tag (i2 = i3)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if self.round = setup.shape.DEAL
    then
      let i4 ← setup.summed shape self.round self.pairs.place
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := i4 }
      let (r1, self1) ← setup.Run.list moulin_mpcengineEngineInst self shape s
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i5 := Slice.len spans
        let (self2, out, passed) ←
          setup.Run.linked_loop1 moulin_mpcengineEngineInst
            { start := 0#usize, «end» := i5 } self1 shape opened1 val
            (core.result.Result.Ok ())
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch passed
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let i6 ← self.round + 1#usize
          if i6 < setup.shape.TOSS
          then
            let s1 := alloc.vec.Vec.deref out
            ct.open_slice core.marker.CopyU8 s1
            ok (core.result.Result.Ok out, self2)
          else
            let v ← moulin_mpc.toss.Tosses.opening self2.tosses 4#u8
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
                (alloc.vec.Vec Std.U8) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            setup.Run.send moulin_mpcengineEngineInst
              {
                self2
                  with
                  listed := (alloc.vec.Vec.new Std.U8),
                  ends :=
                    (alloc.vec.Vec.new glaze_lasting.setup.transfers.Pair)
              } setup.shape.TOSS ret
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
          ok (r2, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r2, self1)
    else
      let i4 := Slice.len spans
      let (self1, out, passed) ←
        setup.Run.linked_loop2 moulin_mpcengineEngineInst
          { start := 0#usize, «end» := i4 } self shape opened1
          (alloc.vec.Vec.new Std.U8) (core.result.Result.Ok ())
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch passed
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i5 ← self.round + 1#usize
        if i5 < setup.shape.TOSS
        then
          let s := alloc.vec.Vec.deref out
          ct.open_slice core.marker.CopyU8 s
          ok (core.result.Result.Ok out, self1)
        else
          let v ← moulin_mpc.toss.Tosses.opening self1.tosses 4#u8
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          setup.Run.send moulin_mpcengineEngineInst
            {
              self1
                with
                listed := (alloc.vec.Vec.new Std.U8),
                ends := (alloc.vec.Vec.new glaze_lasting.setup.transfers.Pair)
            } setup.shape.TOSS ret
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::deal]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Run.deal_loop0.body
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (iter : core.ops.range.Range Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) ×
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
    (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done values)
  | some x =>
    let v ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let f ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v x
    let v1 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) s
    let f1 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v1 x
    let f2 ← moulin_core.field.Fp.Insts.CoreOpsArithAddFpFp.add f f1
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let (_, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        moulin_core.field.Fp) v2 x
    let v3 := index_mut_back f2
    let values1 := deref_mut_back v3
    ok (cont (iter1, values1))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::deal]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Run.deal_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => setup.Run.deal_loop0.body s iter1 values1)
    (iter, values)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::deal]: loop body 1:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Run.deal_loop1.body
  (a : Array Std.U8 64#usize) (own : Std.Usize) (f : params.Form)
  (i : Std.Usize) (i1 : Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (draws : glaze_lasting.draws.Draws) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec glaze_lasting.setup.transfers.Pair)
  (v1 : alloc.vec.Vec (Option setup.keys.Side))
  (v2 : alloc.vec.Vec (Option setup.keys.Held)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    glaze_lasting.setup.transfers.Pair) × (alloc.vec.Vec (Option
    setup.keys.Side)) × (alloc.vec.Vec (Option setup.keys.Held)))
    ((alloc.vec.Vec glaze_lasting.setup.transfers.Pair) × (alloc.vec.Vec
    (Option setup.keys.Side)) × (alloc.vec.Vec (Option setup.keys.Held))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2))
  | some k =>
    let j ← setup.tie.partner own k
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let s := alloc.vec.Vec.deref v3
    let handed ←
      setup.share.of_pair { form := f, threshold := i, parties := i1 } draws
        own j s
    let i2 ←
      setup.shape.Shape.transfers { form := f, threshold := i, parties := i1 }
    let p ← glaze_lasting.setup.transfers.Pair.new a own j handed i2
    let v4 ← alloc.vec.Vec.push v p
    let v5 ← alloc.vec.Vec.push v1 none
    let v6 ← alloc.vec.Vec.push v2 none
    ok (cont (iter1, v4, v5, v6))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::deal]: loop 1:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Run.deal_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (own : Std.Usize) (v : alloc.vec.Vec glaze_lasting.setup.transfers.Pair)
  (v1 : alloc.vec.Vec (Option setup.keys.Side))
  (v2 : alloc.vec.Vec (Option setup.keys.Held)) (f : params.Form)
  (i : Std.Usize) (i1 : Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (draws : glaze_lasting.draws.Draws) :
  Result ((alloc.vec.Vec glaze_lasting.setup.transfers.Pair) × (alloc.vec.Vec
    (Option setup.keys.Side)) × (alloc.vec.Vec (Option setup.keys.Held)))
  := do
  loop
    (fun (iter1, v3, v4, v5) => setup.Run.deal_loop1.body a own f i i1 values
      draws iter1 v3 v4 v5)
    (iter, v, v1, v2)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::deal]: loop body 2:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.Run.deal_loop2.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (setup.Run E) ×
    (alloc.vec.Vec Std.U8)) ((core.result.Result (alloc.vec.Vec Std.U8)
    glaze_lasting.error.Abort) × (setup.Run E)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let s := alloc.vec.Vec.deref out
    ct.open_slice core.marker.CopyU8 s
    ok (done (core.result.Result.Ok out, self))
  | some k =>
    let s ← lift (Array.to_slice (Std.Array.empty Std.U8))
    let (r, self1) ←
      setup.Run.toward moulin_mpcengineEngineInst self
        { form := f, threshold := i, parties := i1 } k setup.shape.DEAL s
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let s1 := alloc.vec.Vec.deref val
      let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      ok (cont (iter1, self1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (done (r1, self1))

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::deal]: loop 2:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.Run.deal_loop2
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  loop
    (fun (iter1, self1, out1) => setup.Run.deal_loop2.body
      moulin_mpcengineEngineInst f i i1 iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::deal]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.deal
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) (sums : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let values ←
    moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
      moulin_core.field.Fp)
  let v ←
    moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
      (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
      moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) self.rest
  let i := alloc.vec.Vec.len v
  let v1 ← moulin_core.pack.Vector.values i
  let s ← lift (Array.to_slice (Array.make 1#usize [ v1 ]))
  let b ← moulin_core.pack.fits s sums
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Form b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let t ← moulin_mpc.toss.Tosses.keep self.tosses landed 1#usize
    let (v2, deref_mut_back) ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let v3 ←
      moulin_core.pack.read_into
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar sums v2
    let values1 := deref_mut_back v3
    let v4 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values1
    let i1 := alloc.vec.Vec.len v4
    let values2 ←
      setup.Run.deal_loop0 { start := 0#usize, «end» := i1 } self.rest values1
    let v5 ←
      moulin_mpc.channel.Landed.values
        moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
    let s1 := alloc.vec.Vec.deref v5
    let v6 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes) self.w
    let s2 := alloc.vec.Vec.deref v6
    let (out, share) ←
      setup.share.deal shape self.pairs self.channel.digest s1 s2
    let s3 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new
        moulin_core.field.Fp)
    let s4 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_mpc.ring.int192.I192.Insts.ZeroizeDefaultIsZeroes)
        (alloc.vec.Vec.new moulin_mpc.ring.int192.I192)
    let o ← core.option.Option.as_ref self.draws
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let i2 ← shape.parties - 1#usize
      let v7 ← alloc.vec.Vec.reserve_exact Global self.ends i2
      let i3 ← shape.parties - 1#usize
      let v8 ← alloc.vec.Vec.reserve_exact Global self.proving i3
      let i4 ← shape.parties - 1#usize
      let v9 ← alloc.vec.Vec.reserve_exact Global self.holding i4
      let i5 ← shape.parties - 1#usize
      let (v10, v11, v12) ←
        setup.Run.deal_loop1 { start := 0#usize, «end» := i5 } self.channel.sid
          self.pairs.place v7 v8 v9 shape.form shape.threshold shape.parties
          values2 val
      let i6 ← shape.parties - 1#usize
      setup.Run.deal_loop2 moulin_mpcengineEngineInst
        { start := 0#usize, «end» := i6 }
        {
          self
            with
            tosses := t,
            rest := s3,
            w := s4,
            share,
            ends := v10,
            proving := v11,
            holding := v12
        } shape.form shape.threshold shape.parties out
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8)
          glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      ok (r2, { self with tosses := t, rest := s3, w := s4, share })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::hand_over]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.hand_over
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let (o, o1) := core.option.Option.take self.kept
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let o2 ← core.option.Option.as_ref self.draws
    let r1 ← moulin_mpc.error.due o2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let (beside1, rest) ←
        setup.share.hand_over shape self.pairs val1 self.channel.digest
          val.handed
      let (lifted, w) ←
        setup.share.raise shape self.pairs val1 self.channel.digest val.v
      let (commitments, v) ←
        core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault Std.U8)
          self.commitments
      let y ←
        lift (Std.Array.to_slice (Array.make 2#usize [ lifted, commitments ] :
          Array (alloc.vec.Vec Std.U8) 2#usize))
      let ret := alloc.slice.Slice.into_vec y
      let (r2, self1) ←
        setup.Run.send moulin_mpcengineEngineInst
          {
            self
              with
              commitments := v, kept := o1, row := (some val.row), rest, w
          } setup.shape.LIFT ret
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let s := alloc.vec.Vec.deref beside1
        let val3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val2 s
        let s1 := alloc.vec.Vec.deref val3
        ct.open_slice core.marker.CopyU8 s1
        ok (core.result.Result.Ok val3, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame
            glaze_lasting.error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8)
          glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
      ok (r2, { self with kept := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8)
        glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with kept := o1 })

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::engine]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.engine
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (crs : moulin_mpc.crs.Crs) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) glaze_lasting.error.Abort)
    × (setup.Run E))
  := do
  let s := alloc.vec.Vec.deref self.channel.parties.signers
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let held ← moulin_mpc.crs.Crs.holds crs self.channel.crs_seed s l
  let r ← glaze_lasting.error.check glaze_lasting.error.Abort.Task held
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    match self.round.val with
    | 0 =>
      let c ← moulin_mpc.coins.Coins.derive self.coins self.channel.sid
      let a ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.Array.Insts.Moulin_coreSecretWipe 64#usize (zeroize.Zeroize.Blanket
          U8.Insts.ZeroizeDefaultIsZeroes)) self.later
      let d ← glaze_lasting.draws.Draws.new a self.channel.sid
      let a1 := Array.repeat 64#usize 0#u8
      let s1 ←
        moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
          64#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          a1
      let (r1, t) ← moulin_mpc.toss.Tosses.draw self.tosses self.channel c
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let (r2, p) ←
          moulin_mpc.prep.Prep.upload moulin_mpcengineEngineInst self.prep crs
            self.channel c
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let i ← 0#usize + 1#usize
          setup.Run.send moulin_mpcengineEngineInst
            {
              self
                with
                coins := c,
                later := s1,
                draws := (some d),
                prep := p,
                tosses := t,
                commitments := val
            } i val1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8)
              glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
          ok (r3,
            {
              self
                with
                coins := c,
                later := s1,
                draws := (some d),
                prep := p,
                tosses := t,
                commitments := val
            })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8)
            glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
        ok (r2,
          { self with coins := c, later := s1, draws := (some d), tosses := t })
    | 1 =>
      let t ← moulin_mpc.toss.Tosses.keep self.prep.tosses landed 0#usize
      let (r1, p) ←
        moulin_mpc.prep.Prep.key moulin_mpcengineEngineInst
          { self.prep with tosses := t } self.channel self.coins landed 1#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← 1#usize + 1#usize
        setup.Run.send moulin_mpcengineEngineInst { self with prep := p } i val
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8)
            glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
        ok (r2, { self with prep := p })
    | 2 =>
      let (r1, p) ←
        moulin_mpc.prep.Prep.multiply moulin_mpcengineEngineInst self.prep crs
          self.channel self.coins landed
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let i ← 2#usize + 1#usize
        setup.Run.send moulin_mpcengineEngineInst { self with prep := p } i val
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8)
            glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
        ok (r2, { self with prep := p })
    | 3 =>
      let (r1, p) ←
        moulin_mpc.prep.Prep.take_products moulin_mpcengineEngineInst 
          self.prep self.channel landed 0#usize
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let (r2, p1) ← setup.program.open shape p.program
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let r3 ←
            moulin_mpc.prep.Prep.opening moulin_mpcengineEngineInst
              { p with program := p1 } self.channel
          let i ← 3#usize + 1#usize
          setup.Run.send moulin_mpcengineEngineInst
            { self with prep := { p with program := p1 }, made := (some val) }
            i r3.data
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame
              glaze_lasting.error.Abort) residual
          ok (r3, { self with prep := { p with program := p1 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8)
            glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
        ok (r2, { self with prep := p })
    | _ =>
      if self.round = 4#usize
      then
        let v ←
          moulin_mpc.channel.Landed.values
            moulin_core.field.Fp.Insts.Moulin_coreFieldScalar landed 0#usize
        let s1 := alloc.vec.Vec.deref v
        let p ← moulin_mpc.program.Program.receive self.prep.program s1
        let (o, o1) := core.option.Option.take self.made
        let r1 ← moulin_mpc.error.due o
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let k ← setup.program.Made.keep val shape p
          let i ← self.round - 4#usize
          let (r2, p1, c) ←
            moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst
              { self.prep with program := p } i crs self.channel self.coins
              landed
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let i1 ← self.round + 1#usize
            setup.Run.send moulin_mpcengineEngineInst
              { self with coins := c, prep := p1, made := o1, kept := (some k)
              } i1 val1.data
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r3 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8)
                glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
            ok (r3,
              { self with coins := c, prep := p1, made := o1, kept := (some k)
              })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8)
              glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
          ok (r2,
            { self with prep := { self.prep with program := p }, made := o1 })
      else
        let i ← self.round - 4#usize
        let (r1, p, c) ←
          moulin_mpc.prep.Prep.final_check moulin_mpcengineEngineInst 
            self.prep i crs self.channel self.coins landed
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let i1 ← self.round + 1#usize
          setup.Run.send moulin_mpcengineEngineInst
            { self with coins := c, prep := p } i1 val.data
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8)
              glaze_lasting.error.Abort.Insts.CoreConvertFromAbort residual
          ok (r2, { self with coins := c, prep := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame
        glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::spans]: loop body 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting_samples.setup.spans_loop.body
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (round : Std.Usize)
  (own : Std.Usize) (reply : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec (Std.Usize × Std.Usize))) (core.result.Result (alloc.vec.Vec
    (Std.Usize × Std.Usize)) glaze_lasting.error.Abort))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none =>
    let i2 := Slice.len reply
    let r ←
      glaze_lasting.error.check glaze_lasting.error.Abort.Form (i2 = «at»)
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      ok (done (core.result.Result.Ok out))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.Usize × Std.Usize)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (done r1)
  | some k =>
    let i2 ← setup.tie.partner own k
    let o1 ←
      setup.shape.Shape.span { form := f, threshold := i, parties := i1 } round
        i2 own reply «at»
    let r ← core.option.Option.ok_or o1 glaze_lasting.error.Abort.Form
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let out1 ← alloc.vec.Vec.push out val
      let (_, at1) := val
      ok (cont (iter1, at1, out1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec (Std.Usize × Std.Usize)) (core.convert.FromSame
          glaze_lasting.error.Abort) residual
      ok (done r1)

/-- [glaze_lasting_samples::setup::spans]: loop 0:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting_samples.setup.spans_loop
  (iter : core.ops.range.Range Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (round : Std.Usize) (own : Std.Usize) (reply : Slice Std.U8)
  («at» : Std.Usize) (out : alloc.vec.Vec (Std.Usize × Std.Usize)) :
  Result (core.result.Result (alloc.vec.Vec (Std.Usize × Std.Usize))
    glaze_lasting.error.Abort)
  := do
  loop
    (fun (iter1, at1, out1) => setup.spans_loop.body f i i1 round own reply
      iter1 at1 out1)
    (iter, «at», out)

/-- [glaze_lasting_samples::setup::spans]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.spans
  (shape : setup.shape.Shape) (round : Std.Usize) (own : Std.Usize)
  (reply : Slice Std.U8) («at» : Std.Usize) :
  Result (core.result.Result (alloc.vec.Vec (Std.Usize × Std.Usize))
    glaze_lasting.error.Abort)
  := do
  let out := alloc.vec.Vec.with_capacity (Std.Usize × Std.Usize) shape.parties
  let i ← shape.parties - 1#usize
  setup.spans_loop { start := 0#usize, «end» := i } shape.form shape.threshold
    shape.parties round own reply «at» out

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Run<E>}::take]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Run.take
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (crs : moulin_mpc.crs.Crs) (reply : Slice Std.U8) :
  Result ((core.result.Result setup.Step glaze_lasting.error.Abort) ×
    (setup.Run E))
  := do
  let shape ← setup.shape.Shape.Insts.CoreCloneClone.clone self.request.shape
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let fields ←
    setup.shape.Shape.fields moulin_mpcengineEngineInst shape self.round l
  let s := alloc.vec.Vec.deref fields
  let v ← moulin_mpc.wire.common_to s self.channel.parties self.pairs.place
  let s1 := alloc.vec.Vec.deref v
  let i ← moulin_core.pack.len s1
  let s2 := alloc.vec.Vec.deref fields
  let v1 ← moulin_mpc.wire.private_to s2 self.channel.parties self.pairs.place
  let s3 := alloc.vec.Vec.deref v1
  let i1 ← moulin_core.pack.len s3
  let cut ← i + i1
  let i2 ← setup.summed shape self.round self.pairs.place
  let i3 ← cut + i2
  let r ← setup.spans shape self.round self.pairs.place reply i3
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    if setup.shape.DEAL <= self.round
    then
      if self.round < setup.shape.TOSS
      then
        if self.round = setup.shape.LISTS
        then
          let s4 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
              { «end» := cut }
          let (r1, c) ← moulin_mpc.channel.Channel.receive self.channel s4
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let s5 ← moulin_mpc.channel.Landed.impl.common val1 0#usize
            let v2 ← alloc.slice.Slice.to_vec core.clone.CloneU8 s5
            let s6 := alloc.vec.Vec.deref val
            let (r2, self1) ←
              setup.Run.linked moulin_mpcengineEngineInst
                { self with channel := c, listed := v2 } shape
                self.channel.digest reply s6
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (setup.Step.Send val2), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                  residual
              ok (r3, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                setup.Step glaze_lasting.error.Abort.Insts.CoreConvertFromAbort
                residual
            ok (r2, { self with channel := c })
        else
          let s4 := alloc.vec.Vec.deref val
          let (r1, self1) ←
            setup.Run.linked moulin_mpcengineEngineInst self shape
              self.channel.digest reply s4
          let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            ok (core.result.Result.Ok (setup.Step.Send val1), self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r2 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                residual
            ok (r2, self1)
      else
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
            { «end» := cut }
        let (r1, c) ← moulin_mpc.channel.Channel.receive self.channel s4
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          if 0#usize <= self.round
          then
            if self.round < 9#usize
            then
              let (r2, self1) ←
                setup.Run.engine moulin_mpcengineEngineInst
                  { self with channel := c } crs shape val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            else
              match self.round.val with
              | 9 =>
                let (r2, self1) ←
                  setup.Run.hand_over moulin_mpcengineEngineInst
                    { self with channel := c } shape
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  ok (core.result.Result.Ok (setup.Step.Send val2), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame
                      glaze_lasting.error.Abort) residual
                  ok (r3, self1)
              | 10 =>
                let s5 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    reply { start := cut }
                let (r2, self1) ←
                  setup.Run.deal moulin_mpcengineEngineInst
                    { self with channel := c } shape val1 s5
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  ok (core.result.Result.Ok (setup.Step.Send val2), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame
                      glaze_lasting.error.Abort) residual
                  ok (r3, self1)
              | 19 =>
                let (r2, self1) ←
                  setup.Run.claim moulin_mpcengineEngineInst
                    { self with channel := c } shape val1
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  ok (core.result.Result.Ok (setup.Step.Send val2), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame
                      glaze_lasting.error.Abort) residual
                  ok (r3, self1)
              | 20 =>
                let (r2, self1) ←
                  setup.Run.claimed moulin_mpcengineEngineInst
                    { self with channel := c } shape self.channel.digest val1
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  ok (core.result.Result.Ok (setup.Step.Send val2), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame
                      glaze_lasting.error.Abort) residual
                  ok (r3, self1)
              | 21 =>
                let (r2, self1) ←
                  setup.Run.tie moulin_mpcengineEngineInst
                    { self with channel := c } shape val1
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  ok (core.result.Result.Ok (setup.Step.Send val2), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame
                      glaze_lasting.error.Abort) residual
                  ok (r3, self1)
              | 22 =>
                let (r2, self1) ←
                  setup.Run.tied moulin_mpcengineEngineInst
                    { self with channel := c } shape self.channel.digest val1
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val2 =>
                  ok (core.result.Result.Ok (setup.Step.Send val2), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame
                      glaze_lasting.error.Abort) residual
                  ok (r3, self1)
              | _ =>
                setup.Run.store moulin_mpcengineEngineInst
                  { self with channel := c } shape val1
          else
            match self.round.val with
            | 9 =>
              let (r2, self1) ←
                setup.Run.hand_over moulin_mpcengineEngineInst
                  { self with channel := c } shape
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 10 =>
              let s5 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                  { start := cut }
              let (r2, self1) ←
                setup.Run.deal moulin_mpcengineEngineInst
                  { self with channel := c } shape val1 s5
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 19 =>
              let (r2, self1) ←
                setup.Run.claim moulin_mpcengineEngineInst
                  { self with channel := c } shape val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 20 =>
              let (r2, self1) ←
                setup.Run.claimed moulin_mpcengineEngineInst
                  { self with channel := c } shape self.channel.digest val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 21 =>
              let (r2, self1) ←
                setup.Run.tie moulin_mpcengineEngineInst
                  { self with channel := c } shape val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 22 =>
              let (r2, self1) ←
                setup.Run.tied moulin_mpcengineEngineInst
                  { self with channel := c } shape self.channel.digest val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | _ =>
              setup.Run.store moulin_mpcengineEngineInst
                { self with channel := c } shape val1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              setup.Step glaze_lasting.error.Abort.Insts.CoreConvertFromAbort
              residual
          ok (r2, { self with channel := c })
    else
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := cut }
      let (r1, c) ← moulin_mpc.channel.Channel.receive self.channel s4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        if 0#usize <= self.round
        then
          if self.round < 9#usize
          then
            let (r2, self1) ←
              setup.Run.engine moulin_mpcengineEngineInst
                { self with channel := c } crs shape val1
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (setup.Step.Send val2), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                  residual
              ok (r3, self1)
          else
            match self.round.val with
            | 9 =>
              let (r2, self1) ←
                setup.Run.hand_over moulin_mpcengineEngineInst
                  { self with channel := c } shape
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 10 =>
              let s5 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                  { start := cut }
              let (r2, self1) ←
                setup.Run.deal moulin_mpcengineEngineInst
                  { self with channel := c } shape val1 s5
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 19 =>
              let (r2, self1) ←
                setup.Run.claim moulin_mpcengineEngineInst
                  { self with channel := c } shape val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 20 =>
              let (r2, self1) ←
                setup.Run.claimed moulin_mpcengineEngineInst
                  { self with channel := c } shape self.channel.digest val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 21 =>
              let (r2, self1) ←
                setup.Run.tie moulin_mpcengineEngineInst
                  { self with channel := c } shape val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | 22 =>
              let (r2, self1) ←
                setup.Run.tied moulin_mpcengineEngineInst
                  { self with channel := c } shape self.channel.digest val1
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val2 =>
                ok (core.result.Result.Ok (setup.Step.Send val2), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame
                    glaze_lasting.error.Abort) residual
                ok (r3, self1)
            | _ =>
              setup.Run.store moulin_mpcengineEngineInst
                { self with channel := c } shape val1
        else
          match self.round.val with
          | 9 =>
            let (r2, self1) ←
              setup.Run.hand_over moulin_mpcengineEngineInst
                { self with channel := c } shape
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (setup.Step.Send val2), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                  residual
              ok (r3, self1)
          | 10 =>
            let s5 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                { start := cut }
            let (r2, self1) ←
              setup.Run.deal moulin_mpcengineEngineInst
                { self with channel := c } shape val1 s5
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (setup.Step.Send val2), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                  residual
              ok (r3, self1)
          | 19 =>
            let (r2, self1) ←
              setup.Run.claim moulin_mpcengineEngineInst
                { self with channel := c } shape val1
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (setup.Step.Send val2), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                  residual
              ok (r3, self1)
          | 20 =>
            let (r2, self1) ←
              setup.Run.claimed moulin_mpcengineEngineInst
                { self with channel := c } shape self.channel.digest val1
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (setup.Step.Send val2), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                  residual
              ok (r3, self1)
          | 21 =>
            let (r2, self1) ←
              setup.Run.tie moulin_mpcengineEngineInst
                { self with channel := c } shape val1
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (setup.Step.Send val2), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                  residual
              ok (r3, self1)
          | 22 =>
            let (r2, self1) ←
              setup.Run.tied moulin_mpcengineEngineInst
                { self with channel := c } shape self.channel.digest val1
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val2 =>
              ok (core.result.Result.Ok (setup.Step.Send val2), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame glaze_lasting.error.Abort)
                  residual
              ok (r3, self1)
          | _ =>
            setup.Run.store moulin_mpcengineEngineInst
              { self with channel := c } shape val1
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            setup.Step glaze_lasting.error.Abort.Insts.CoreConvertFromAbort
            residual
        ok (r2, { self with channel := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        setup.Step (core.convert.FromSame glaze_lasting.error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting_samples::setup::{glaze_lasting_samples::setup::Party<E>}::round]:
    Source: 'glaze/lasting-samples/src/setup.rs' -/
def _root_.glaze_lasting_samples.setup.Party.round
  {E : Type} (AllowedInst : setup.Allowed E) (self : setup.Party E)
  (crs : moulin_mpc.crs.Crs) (reply : Slice Std.U8) :
  Result ((core.result.Result setup.Step glaze_lasting.error.Abort) ×
    (setup.Party E))
  := do
  let (o, o1) := core.option.Option.take self.run
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (r1, run) ←
      setup.Run.take AllowedInst.moulin_mpcengineEngineInst val crs reply
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      match val1 with
      | setup.Step.Send _ =>
        let i ← run.round + 1#usize
        ok (core.result.Result.Ok val1,
          { run := (some { run with round := i }) })
      | setup.Step.Done _ => ok (core.result.Result.Ok val1, { run := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          setup.Step (core.convert.FromSame glaze_lasting.error.Abort) residual
      ok (r2, { run := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        setup.Step glaze_lasting.error.Abort.Insts.CoreConvertFromAbort
        residual
    ok (r1, { run := o1 })

end glaze_lasting_samples
