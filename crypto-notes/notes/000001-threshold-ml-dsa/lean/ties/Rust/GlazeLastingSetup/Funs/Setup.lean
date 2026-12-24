-- Written by code/translate.sh from the crate glaze-lasting. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.GlazeLastingSetup.Types
import Rust.GlazeLastingSetup.Funs.SetupProgram
import Rust.GlazeLastingSetup.Funs.SetupRows
import Rust.GlazeLastingSetup.Funs.SetupShape
import Rust.GlazeLastingSetup.Funs.SetupShare
import Rust.Std.Extra.VecRemove
import Rust.Std.Extra.Zeroizing
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace glaze_lasting

variable [X : Ext]

/-- [glaze_lasting::setup::{glaze_lasting::setup::Request}::seed]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Request.seed
  (self : setup.Request) : Result (Array Std.U8 64#usize) := do
  let seed := Array.repeat 64#usize 0#u8
  let s ← lift (Array.to_slice self.key)
  let s1 ← lift (Array.to_slice (Array.make 1#usize [ s ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-joined/engine-crs") s1
  let (s2, to_slice_mut_back) ← lift (Array.to_slice_mut seed)
  let (_, s3) ← glaze.draw.Draw.fill d s2
  ok (to_slice_mut_back s3)

/-- [glaze_lasting::setup::ETA]
    Source: 'glaze/lasting/src/setup.rs' -/
@[global_simps, irreducible] def _root_.glaze_lasting.setup.ETA : Std.Usize := 1#usize

/-- [glaze_lasting::setup::DESIGN]
    Source: 'glaze/lasting/src/setup.rs' -/
@[global_simps, irreducible]
def _root_.glaze_lasting.setup.DESIGN : Array Std.U8 8#usize :=
  Array.make 8#usize [
    103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 108#u8, 115#u8
    ]

/-- [glaze_lasting::setup::{glaze_lasting::setup::Request}::task]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Request.task_loop0.body
  (numbers : Array Std.Usize 11#usize) (iter : core.ops.range.Range Std.Usize)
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

/-- [glaze_lasting::setup::{glaze_lasting::setup::Request}::task]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Request.task_loop0
  (iter : core.ops.range.Range Std.Usize) (numbers : Array Std.Usize 11#usize)
  (record : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, record1) => setup.Request.task_loop0.body numbers iter1
      record1)
    (iter, record)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Request}::task]: loop body 1:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Request.task_loop1.body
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

/-- [glaze_lasting::setup::{glaze_lasting::setup::Request}::task]: loop 1:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Request.task_loop1
  (iter : core.ops.range.Range Std.Usize) (signers : alloc.vec.Vec Std.U8) :
  Result (alloc.vec.Vec Std.U8)
  := do
  loop
    (fun (iter1, signers1) => setup.Request.task_loop1.body iter1 signers1)
    (iter, signers)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Request}::task]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Request.task
  (self : setup.Request) : Result moulin_mpc.task.Task := do
  let i ← lift (UScalar.cast .Usize zq.FOLD)
  let i1 ← lift (UScalar.cast .Usize params.TIE_BITS)
  let «name» := Array.repeat 64#usize 0#u8
  let s ←
    lift (Array.to_slice
      (Array.make 11#usize [
        params.DEGREE, zq.BITS, i, setup.ETA, params.WIDTH, params.COLUMNS,
        params.TIE_LANES, i1, params.LIFT.draws, params.TIE.draws, params.BASE
        ]))
  let i2 := Slice.len s
  let record ←
    setup.Request.task_loop0 { start := 0#usize, «end» := i2 }
      (Array.make 11#usize [
        params.DEGREE, zq.BITS, i, setup.ETA, params.WIDTH, params.COLUMNS,
        params.TIE_LANES, i1, params.LIFT.draws, params.TIE.draws, params.BASE
        ]) (alloc.vec.Vec.new Std.U8)
  let i3 ← lift (IScalar.hcast .U64 setup.shape.SEVEN_WIDTHS)
  let a ← lift (core.num.U64.to_le_bytes i3)
  let s1 ← lift (Array.to_slice a)
  let record1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 record s1
  let i4 ← lift (UScalar.cast .U8 self.shape.threshold)
  let s2 ← lift (Array.to_slice (Array.make 1#usize [ i4 ]))
  let a1 ← params.Form.bytes self.shape.form
  let s3 ← lift (Array.to_slice a1)
  let s4 := alloc.vec.Vec.deref record1
  let s5 ← lift (Array.to_slice (Array.make 3#usize [ s2, s3, s4 ]))
  let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/setup-task") s5
  let (s6, to_slice_mut_back) ← lift (Array.to_slice_mut «name»)
  let (_, s7) ← glaze.draw.Draw.fill d s6
  let name1 := to_slice_mut_back s7
  let signers ←
    setup.Request.task_loop1 { start := 0#usize, «end» := self.shape.parties }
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

/-- [glaze_lasting::setup::summed]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.summed
  (shape : setup.shape.Shape) (round : Std.Usize) (h : Std.Usize) :
  Result Std.Usize
  := do
  match round.val with
  | 10 =>
    let i ← setup.shape.Shape.handed shape h
    let v ← moulin_core.pack.Vector.values i
    moulin_core.pack.Vector.len v
  | 11 => let i ← setup.shape.Shape.sums shape
          zq.bytes i
  | _ => ok 0#usize

/-- Trait implementation: [glaze_lasting::setup::{impl glaze_lasting::setup::sealed::Sealed for moulin_mpc::engine::lattice::Lattice}]
    Source: 'glaze/lasting/src/setup.rs' -/
@[reducible]
def _root_.glaze_lasting.moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lastingSetupSealedSealed :
  setup.sealed.Sealed moulin_mpc.engine.lattice.Lattice := {
}

/-- Trait implementation: [glaze_lasting::setup::{impl glaze_lasting::setup::Allowed for moulin_mpc::engine::lattice::Lattice}]
    Source: 'glaze/lasting/src/setup.rs' -/
@[reducible]
def _root_.glaze_lasting.moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lastingSetupAllowed :
  setup.Allowed moulin_mpc.engine.lattice.Lattice := {
  moulin_mpcengineEngineInst :=
    moulin_mpc.engine.lattice.Lattice.Insts.Moulin_mpcEngineEngine
  sealedSealedInst :=
    moulin_mpc.engine.lattice.Lattice.Insts.Glaze_lastingSetupSealedSealed
}

/-- [glaze_lasting::setup::{impl core::clone::Clone for glaze_lasting::setup::Request}::clone]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Request.Insts.CoreCloneClone.clone
  (self : setup.Request) : Result setup.Request := do
  let a ← core.array.CloneArray.clone core.clone.CloneU8 self.key
  let s ← setup.shape.Shape.Insts.CoreCloneClone.clone self.shape
  ok { key := a, shape := s }

/-- Trait implementation: [glaze_lasting::setup::{impl core::clone::Clone for glaze_lasting::setup::Request}]
    Source: 'glaze/lasting/src/setup.rs' -/
@[reducible]
def _root_.glaze_lasting.setup.Request.Insts.CoreCloneClone : core.clone.Clone setup.Request := {
  clone := setup.Request.Insts.CoreCloneClone.clone
}

/-- [glaze_lasting::setup::{glaze_lasting::setup::Request}::new]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Request.new
  (key : Array Std.U8 64#usize) (threshold : Std.Usize) (parties : Std.Usize)
  (form : params.Form) :
  Result (core.result.Result setup.Request error.Abort)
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
  let r ← error.check error.Abort.Task b
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok { key, shape := { form, threshold, parties } })
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      setup.Request (core.convert.FromSame error.Abort) residual

/-- [glaze_lasting::setup::{glaze_lasting::setup::Request}::expand]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Request.expand
  (self : setup.Request) (crs : moulin_mpc.crs.Crs) :
  Result moulin_mpc.crs.Crs
  := do
  let a ← setup.Request.seed self
  let t ← setup.Request.task self
  let s := alloc.vec.Vec.deref t.signers
  let l ← setup.shape.Shape.layout self.shape
  moulin_mpc.crs.Crs.expand_for crs (some a) s l

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::send]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.send
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (round : Std.Usize)
  (data : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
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
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual
    ok (r2, { self with channel := c })

/-- [glaze_lasting::setup::{glaze_lasting::setup::Party<E>}::start]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Party.start_loop.body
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

/-- [glaze_lasting::setup::{glaze_lasting::setup::Party<E>}::start]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Party.start_loop
  (iter : core.ops.range.Range Std.Usize) (all : alloc.vec.Vec Std.Usize) :
  Result (alloc.vec.Vec Std.Usize)
  := do
  loop
    (fun (iter1, all1) => setup.Party.start_loop.body iter1 all1)
    (iter, all)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Party<E>}::start]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Party.start
  {E : Type} (AllowedInst : setup.Allowed E) (crs : moulin_mpc.crs.Crs)
  (member1 : member.Member) (request : setup.Request) (task : Slice Std.U8)
  (count : Std.U64) (fresh : Array Std.U8 64#usize) :
  Result (core.result.Result ((setup.Party E) × (alloc.vec.Vec Std.U8))
    error.Abort)
  := do
  let expected ← setup.Request.task request
  let layout1 ← setup.shape.Shape.layout request.shape
  let r ← moulin_mpc.task.Task.is expected task
  let b ← core.result.Result.is_ok r
  let b1 : Bool ←
    if b
    then
      do
      let i ← params.MOST_SETUPS
      if count < i
      then
        let a ← member.Member.impl.key member1
        core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a
          request.key
      else ok false
    else ok false
  let r1 ← error.check error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← member.Member.impl.threshold member1
    let b2 : Bool ←
      if i = request.shape.threshold
      then
        do
        let i1 ← member.Member.parties member1
        ok (i1 = request.shape.parties)
      else ok false
    let r2 ← error.check error.Abort.Task b2
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let a ← setup.Request.seed request
      let s := alloc.vec.Vec.deref expected.signers
      let b3 ← moulin_mpc.crs.Crs.holds crs (some a) s layout1
      let r3 ← error.check error.Abort.Task b3
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s1 ← lift (Array.to_slice fresh)
        let b4 ← glaze_joined.keys.blank s1
        let r4 ← error.check error.Abort.Bytes (¬ b4)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let own ← member.Member.impl.party member1
          let a1 := Array.repeat 192#usize 0#u8
          let parts ←
            moulin_core.secret.Secret.new (moulin_core.Array.Insts.Moulin_coreSecretWipe
              192#usize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) a1
          let a2 ← member.Member.pair member1 own
          let s2 ← lift (Array.to_slice a2)
          let i1 ← lift (UScalar.cast .U8 own)
          let s3 ← lift (Array.to_slice (Array.make 1#usize [ i1 ]))
          let a3 ← lift (core.num.U64.to_le_bytes count)
          let s4 ← lift (Array.to_slice a3)
          let s5 ← lift (Array.to_slice fresh)
          let s6 ←
            lift (Array.to_slice (Array.make 5#usize [ s2, s3, task, s4, s5 ]))
          let d ← glaze.draw.Draw.new (Rust.toStr "glaze-lasting/setup-start") s6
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
          let keys ← pairs.Pairs.channel_keys member1 s16
          let r5 ← setup.Request.Insts.CoreCloneClone.clone request
          let a16 ← setup.Request.seed request
          let c ←
            moulin_mpc.channel.Channel.party expected 0#usize own keys (some
              a16)
          let s17 := alloc.vec.Vec.deref all
          let p ← pairs.Pairs.new member1 s17
          let a17 ← member.Member.pair member1 own
          let z ←
            zeroize.Zeroizing.new (Array.Insts.ZeroizeZeroize 32#usize
              (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a17
          let p1 ←
            moulin_mpc.prep.Prep.new AllowedInst.moulin_mpcengineEngineInst
              layout1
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
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new zq.Zq)
          let s21 ←
            moulin_core.secret.Secret.new
              (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
              zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new zq.Zq)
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
                tied := s21,
                own := none,
                ends := (alloc.vec.Vec.new setup.transfers.Pair),
                proving := (alloc.vec.Vec.new (Option columns.Prover)),
                holding := (alloc.vec.Vec.new (Option columns.Verifier)),
                provers := (alloc.vec.Vec.new columns.Prover),
                verifiers := (alloc.vec.Vec.new columns.Verifier),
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
              error.Abort) residual
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
            error.Abort) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
          error.Abort) residual
    | core.ops.control_flow.ControlFlow.Break residual =>
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
        error.Abort) residual
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      ((setup.Party E) × (alloc.vec.Vec Std.U8)) (core.convert.FromSame
      error.Abort) residual

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::store]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.store
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result setup.Step error.Abort) × (setup.Run E))
  := do
  let (r, mc) ← moulin_mpc.check.MacCheck.settle self.mac self.channel landed
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.provers)
    let (s1, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut self.verifiers)
    let (s2, s3) ← setup.rows.lasting shape s s1
    let s4 ←
      moulin_core.secret.Secret.new (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        zq.Zq.Insts.ZeroizeDefaultIsZeroes) (alloc.vec.Vec.new zq.Zq)
    let (s5, s6) := core.mem.replace self.share s4
    let v := deref_mut_back s2
    let (v1, v2) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault columns.Prover) v
    let v3 := deref_mut_back1 s3
    let (v4, v5) ←
      core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault columns.Verifier)
        v3
    let z ←
      zeroize.Zeroizing.Insts.CoreCloneClone.clone (Array.Insts.ZeroizeZeroize
        32#usize (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
        (core.clone.CloneArray 32#usize core.clone.CloneU8) self.own_key
    ok (core.result.Result.Ok (setup.Step.Done
      {
        form := shape.form,
        key := self.request.key,
        party := self.pairs.place,
        threshold := shape.threshold,
        «name» := self.channel.digest,
        sid := self.channel.sid,
        share := s5,
        provers := v1,
        verifiers := v4,
        own := z
      }), { self with share := s6, provers := v2, verifiers := v5, mac := mc })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        setup.Step error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with mac := mc })

/-- [glaze_lasting::setup::room]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.room
  (shape : setup.shape.Shape) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize)))
  := do
  let v := alloc.vec.Vec.with_capacity (Array zq.Zq 31#usize) shape.parties
  zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
    (Array.Insts.ZeroizeZeroize 31#usize (zeroize.Zeroize.Blanket
    zq.Zq.Insts.ZeroizeDefaultIsZeroes))) v

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::tied]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.impl.tied_loop.body
  (p : pairs.Pairs) (v : alloc.vec.Vec columns.Verifier)
  (second : setup.rows.Second) (iter : core.ops.range.Range Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array zq.Zq 31#usize)))) (pairs.Pairs × (zeroize.Zeroizing
    (alloc.vec.Vec (Array zq.Zq 31#usize)))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (p, keys))
  | some k =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)))
        keys
    let i ← setup.rows.partner p.place k
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        columns.Verifier) v k
    let a ← setup.rows.Second.sum second i v2.keys
    let v3 ← alloc.vec.Vec.push v1 a
    let keys1 := deref_mut_back v3
    ok (cont (iter1, keys1))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::tied]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.impl.tied_loop
  (iter : core.ops.range.Range Std.Usize) (p : pairs.Pairs)
  (v : alloc.vec.Vec columns.Verifier) (second : setup.rows.Second)
  (keys : zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize))) :
  Result (pairs.Pairs × (zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq
    31#usize))))
  := do
  loop
    (fun (iter1, keys1) => setup.Run.impl.tied_loop.body p v second iter1
      keys1)
    (iter, keys)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::tied]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.impl.tied
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
  := do
  let (o, o1) := core.option.Option.take self.second
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let keys ← setup.room shape
    let s ← moulin_mpc.channel.Landed.impl.common landed 1#usize
    let i ← params.OPENED
    let r1 ← setup.rows.listed s shape.parties i
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i1 := alloc.vec.Vec.len self.verifiers
      let (p, keys1) ←
        setup.Run.impl.tied_loop { start := 0#usize, «end» := i1 } self.pairs
          self.verifiers val keys
      let s1 ← moulin_mpc.channel.Landed.impl.private landed 2#usize
      let s2 := alloc.vec.Vec.deref self.verifiers
      let s3 := alloc.vec.Vec.deref val1
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          31#usize (zeroize.Zeroize.Blanket
          zq.Zq.Insts.ZeroizeDefaultIsZeroes))) keys1
      let s4 := alloc.vec.Vec.deref v
      let r2 ← setup.rows.test p 22#u8 before s1 s2 s3 s4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let s5 := alloc.vec.Vec.deref val1
        let s6 := alloc.vec.Vec.deref self.lanes
        let r3 ← setup.rows.Second.ties val s5 s6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let s7 ←
            lift (Array.to_slice (Std.Array.empty moulin_mpc.wire.Field))
          let (r4, mc) ← moulin_mpc.check.MacCheck.impl.open self.mac landed s7
          setup.Run.send moulin_mpcengineEngineInst
            { self with pairs := p, second := o1, mac := mc } setup.shape.LAST
            r4.data
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          ok (r4, { self with pairs := p, second := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r3, { self with pairs := p, second := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, { self with second := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with second := o1 })

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::tie]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.tie_loop.body
  (place : Std.Usize) (v : alloc.vec.Vec columns.Prover)
  (second : setup.rows.Second) (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array zq.Zq 31#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array zq.Zq 31#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        columns.Prover) v k
    let a ← setup.rows.Second.sum second place p.tags
    let v2 ← alloc.vec.Vec.push v1 a
    let sums1 := deref_mut_back v2
    ok (cont (iter1, sums1))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::tie]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.tie_loop
  (iter : core.ops.range.Range Std.Usize) (place : Std.Usize)
  (v : alloc.vec.Vec columns.Prover) (second : setup.rows.Second)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize)))
  := do
  loop
    (fun (iter1, sums1) => setup.Run.tie_loop.body place v second iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::tie]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.tie
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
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
      let second ← setup.rows.Second.new shape val1 s self.channel.digest a
      let (o2, o3) := core.option.Option.take self.own
      let r2 ← moulin_mpc.error.due o2
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue val2 =>
        let r3 ← setup.rows.Second.sum second self.pairs.place val2.rows
        let sums ← setup.room shape
        let i := alloc.vec.Vec.len self.provers
        let sums1 ←
          setup.Run.tie_loop { start := 0#usize, «end» := i } self.pairs.place
            self.provers second sums
        let (o4, o5) := core.option.Option.take self.row
        let r4 ← moulin_mpc.error.due o4
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val3 =>
          let s1 := alloc.vec.Vec.deref self.lanes
          let element ← setup.rows.Second.element second val1 val3 s1
          let y ←
            lift (Std.Array.to_slice
              (Array.make 1#usize [
                 (element, alloc.vec.Vec.new moulin_core.field.Fp)
                 ] : Array (moulin_mpc.mac.Opening × (alloc.vec.Vec
              moulin_core.field.Fp)) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          let r5 ←
            moulin_mpc.check.MacCheck.commit self.channel self.coins
              (Array.make 2#usize [
                moulin_mpc.labels.Echo.KeyCommit,
                moulin_mpc.labels.Echo.KeyOpen
                ]) ret
          let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
          match cf4 with
          | core.ops.control_flow.ControlFlow.Continue val4 =>
            let (mac, round) := val4
            let i1 ← params.OPENED
            let s2 ←
              core.array.Array.index (core.ops.index.IndexSlice
                (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) r3
                { «end» := i1 }
            let listed ← zq.pack s2 (alloc.vec.Vec.new Std.U8)
            let (v, _) ← alloc.vec.Vec.remove Global round.data 0#usize
            let v1 ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
                31#usize (zeroize.Zeroize.Blanket
                zq.Zq.Insts.ZeroizeDefaultIsZeroes))) sums1
            let s3 := alloc.vec.Vec.deref v1
            let v2 ← setup.rows.hashes self.pairs 22#u8 self.channel.digest s3
            let y1 ←
              lift (Std.Array.to_slice (Array.make 3#usize [ v, listed, v2 ] :
                Array (alloc.vec.Vec Std.U8) 3#usize))
            let ret1 := alloc.slice.Slice.into_vec y1
            setup.Run.send moulin_mpcengineEngineInst
              {
                self
                  with
                  row := o5,
                  own := o3,
                  first := o1,
                  second := (some second),
                  mac
              } 22#usize ret1
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r6 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
                residual
            ok (r6, { self with row := o5, own := o3, first := o1 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r5 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
              residual
          ok (r5, { self with row := o5, own := o3, first := o1 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
            residual
        ok (r3, { self with own := o3, first := o1 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
          residual
      ok (r2, { self with first := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::claimed]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.claimed_loop.body
  (v : alloc.vec.Vec columns.Verifier) (first : setup.rows.First)
  (iter : core.ops.range.Range Std.Usize)
  (keys : zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array zq.Zq 31#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array zq.Zq 31#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done keys)
  | some k =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)))
        keys
    let v2 ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        columns.Verifier) v k
    let a ← setup.rows.First.sum first v2.keys
    let v3 ← alloc.vec.Vec.push v1 a
    let keys1 := deref_mut_back v3
    ok (cont (iter1, keys1))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::claimed]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.claimed_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec columns.Verifier)
  (first : setup.rows.First)
  (keys : zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize)))
  := do
  loop
    (fun (iter1, keys1) => setup.Run.claimed_loop.body v first iter1 keys1)
    (iter, keys)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::claimed]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.claimed
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (before : Array Std.U8 64#usize) (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
  := do
  let o ← core.option.Option.as_ref self.first
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let keys ← setup.room shape
    let s ← moulin_mpc.channel.Landed.impl.common landed 0#usize
    let r1 ← setup.rows.listed s shape.parties params.WIDTH
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let i := alloc.vec.Vec.len self.verifiers
      let keys1 ←
        setup.Run.claimed_loop { start := 0#usize, «end» := i } self.verifiers
          val keys
      let s1 ← moulin_mpc.channel.Landed.impl.private landed 2#usize
      let s2 := alloc.vec.Vec.deref self.verifiers
      let s3 := alloc.vec.Vec.deref val1
      let v ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          31#usize (zeroize.Zeroize.Blanket
          zq.Zq.Insts.ZeroizeDefaultIsZeroes))) keys1
      let s4 := alloc.vec.Vec.deref v
      let r2 ← setup.rows.test self.pairs 20#u8 before s1 s2 s3 s4
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v1 ← moulin_mpc.channel.Landed.forms landed 1#usize
        let v2 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            moulin_core.pack.Vector) v1 0#usize
        let s5 ← moulin_mpc.channel.Landed.impl.common landed 1#usize
        let v3 ← moulin_core.pack.Vector.read_words v2 s5
        let s6 := alloc.vec.Vec.deref v3
        let r3 ← setup.rows.lanes shape s6
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue val2 =>
          let v4 ← moulin_mpc.toss.Tosses.opening self.tosses 5#u8
          let y ←
            lift (Std.Array.to_slice (Array.make 1#usize [ v4 ] : Array
              (alloc.vec.Vec Std.U8) 1#usize))
          let ret := alloc.slice.Slice.into_vec y
          setup.Run.send moulin_mpcengineEngineInst { self with lanes := val2 }
            21#usize ret
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r4 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          ok (r4, self)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r3, self)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::claim]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.claim_loop.body
  (v : alloc.vec.Vec columns.Prover) (first : setup.rows.First)
  (iter : core.ops.range.Range Std.Usize)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (zeroize.Zeroizing
    (alloc.vec.Vec (Array zq.Zq 31#usize)))) (zeroize.Zeroizing (alloc.vec.Vec
    (Array zq.Zq 31#usize))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done sums)
  | some k =>
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
        31#usize (zeroize.Zeroize.Blanket zq.Zq.Insts.ZeroizeDefaultIsZeroes)))
        sums
    let p ←
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
        columns.Prover) v k
    let a ← setup.rows.First.sum first p.tags
    let v2 ← alloc.vec.Vec.push v1 a
    let sums1 := deref_mut_back v2
    ok (cont (iter1, sums1))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::claim]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.claim_loop
  (iter : core.ops.range.Range Std.Usize) (v : alloc.vec.Vec columns.Prover)
  (first : setup.rows.First)
  (sums : zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize))) :
  Result (zeroize.Zeroizing (alloc.vec.Vec (Array zq.Zq 31#usize)))
  := do
  loop
    (fun (iter1, sums1) => setup.Run.claim_loop.body v first iter1 sums1)
    (iter, sums)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::claim]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.claim
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
  := do
  let r ← moulin_mpc.toss.Tosses.open self.tosses self.channel landed 4#u8
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let a ← moulin_mpc.toss.Coin.impl.sum val
    let first ← setup.rows.First.new shape self.channel.digest a
    let o ← core.option.Option.as_ref self.own
    let r1 ← moulin_mpc.error.due o
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let row ← setup.rows.First.sum first val1.rows
      let sums ← setup.room shape
      let i := alloc.vec.Vec.len self.provers
      let sums1 ←
        setup.Run.claim_loop { start := 0#usize, «end» := i } self.provers
          first sums
      let s ←
        core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice zq.Zq)) row
          { «end» := params.WIDTH }
      let listed ← zq.pack s (alloc.vec.Vec.new Std.U8)
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.tied
      let s1 := alloc.vec.Vec.deref v
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) val1.y
      let s2 := alloc.vec.Vec.deref v1
      let s3 ←
        setup.rows.First.claims first self.pairs self.channel.digest s1 s2
      let v2 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) s3
      let s4 := alloc.vec.Vec.deref v2
      let claims1 ← zq.pack s4 (alloc.vec.Vec.new Std.U8)
      let v3 ←
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
          (alloc.vec.Vec.Insts.ZeroizeZeroize (Array.Insts.ZeroizeZeroize
          31#usize (zeroize.Zeroize.Blanket
          zq.Zq.Insts.ZeroizeDefaultIsZeroes))) sums1
      let s5 := alloc.vec.Vec.deref v3
      let v4 ← setup.rows.hashes self.pairs 20#u8 self.channel.digest s5
      let y ←
        lift (Std.Array.to_slice (Array.make 3#usize [ listed, claims1, v4 ] :
          Array (alloc.vec.Vec Std.U8) 3#usize))
      let ret := alloc.slice.Slice.into_vec y
      setup.Run.send moulin_mpcengineEngineInst
        { self with first := (some first) } 20#usize ret
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
          residual
      ok (r2, self)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::gather]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.gather
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (k : Std.Usize) :
  Result ((core.result.Result Unit error.Abort) × (setup.Run E))
  := do
  let (o, index_mut_back) ←
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
      columns.Prover)) self.proving k
  let (o1, o2) := core.option.Option.take o
  let r ← moulin_mpc.error.due o1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let v ← alloc.vec.Vec.push self.provers val
    let (o3, index_mut_back1) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option
        columns.Verifier)) self.holding k
    let (o4, o5) := core.option.Option.take o3
    let r1 ← moulin_mpc.error.due o4
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue val1 =>
      let v1 ← alloc.vec.Vec.push self.verifiers val1
      let v2 := index_mut_back o2
      let v3 := index_mut_back1 o5
      ok (core.result.Result.Ok (),
        { self with proving := v2, holding := v3, provers := v, verifiers := v1
        })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit error.Abort.Insts.CoreConvertFromAbort residual
      let v1 := index_mut_back o2
      let v2 := index_mut_back1 o5
      ok (r2, { self with proving := v1, holding := v2, provers := v })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit error.Abort.Insts.CoreConvertFromAbort residual
    let v := index_mut_back o2
    ok (r1, { self with proving := v })

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::toward]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.toward
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape) (k : Std.Usize)
  (round : Std.Usize) (turn : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
  := do
  let o ← core.option.Option.as_ref self.draws
  let r ← moulin_mpc.error.due o
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let j ← setup.rows.partner self.pairs.place k
    let size ← setup.shape.Shape.linked shape round self.pairs.place j
    let v := alloc.vec.Vec.with_capacity Std.U8 size
    let out ←
      zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v
    let (v1, deref_mut_back) ←
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
        (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes)) out
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        setup.transfers.Pair) self.ends k
    let i ← round - setup.shape.DEAL
    let (r1, p1) ← setup.transfers.Pair.turn p i val turn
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
      let b ← setup.shape.Shape.grows shape self.pairs.place j
      let i1 ← lift (UScalar.cast_fromBool .Usize b)
      let i2 ← Array.index_usize setup.shape.PROVES i1
      if round = i2
      then
        let v4 := index_mut_back p1
        let (p2, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            setup.transfers.Pair) v4 k
        let (o1, p3) ← setup.transfers.Pair.impl.sending p2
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
            let out1 := deref_mut_back v3
            let (v6, deref_mut_back1) ←
              zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
                (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                U8.Insts.ZeroizeDefaultIsZeroes)) out1
            let (p4, v7) ←
              setup.rows.Own.commit val3 shape self.channel.sid val
                (Array.make 2#usize [ self.pairs.place, j ]) s1 v6
            let (_, index_mut_back2) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
                (Option columns.Prover)) self.proving k
            if size = 0#usize
            then
              let v8 := index_mut_back1 p3
              let v9 := index_mut_back2 (some p4)
              ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
                { self with ends := v8, proving := v9 })
            else
              let i3 ← lift (UScalar.cast .U8 round)
              let out2 := deref_mut_back1 v7
              let v8 ←
                zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
                  (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
                  U8.Insts.ZeroizeDefaultIsZeroes)) out2
              let s2 := alloc.vec.Vec.deref v8
              let v9 ←
                setup.links.seal self.pairs self.channel.sid
                  self.channel.digest j i3 s2
              let v10 := index_mut_back1 p3
              let v11 := index_mut_back2 (some p4)
              ok (core.result.Result.Ok v9,
                { self with ends := v10, proving := v11 })
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
                residual
            let v5 := index_mut_back1 p3
            ok (r4, { self with ends := v5 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
              residual
          let v5 := index_mut_back1 p3
          ok (r3, { self with ends := v5 })
      else
        if size = 0#usize
        then
          let v4 := index_mut_back p1
          ok (core.result.Result.Ok (alloc.vec.Vec.new Std.U8),
            { self with ends := v4 })
        else
          let i3 ← lift (UScalar.cast .U8 round)
          let out1 := deref_mut_back v3
          let v4 ←
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref
              (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket
              U8.Insts.ZeroizeDefaultIsZeroes)) out1
          let s1 := alloc.vec.Vec.deref v4
          let v5 ←
            setup.links.seal self.pairs self.channel.sid self.channel.digest j
              i3 s1
          let v6 := index_mut_back p1
          ok (core.result.Result.Ok v5, { self with ends := v6 })
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      let v2 := index_mut_back p1
      ok (r2, { self with ends := v2 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, self)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::answer]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.answer
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape) (k : Std.Usize)
  (inner : Slice Std.U8) (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result Unit error.Abort) × (setup.Run E) ×
    (alloc.vec.Vec Std.U8))
  := do
  let j ← setup.rows.partner self.pairs.place k
  let grower ← setup.shape.Shape.grows shape j self.pairs.place
  let cut ← setup.shape.Shape.turn shape self.round grower
  let i ← lift (UScalar.cast_fromBool .Usize grower)
  let i1 ← Array.index_usize setup.shape.PROVES i
  if self.round = i1
  then
    let (p, index_mut_back) ←
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
        setup.transfers.Pair) self.ends k
    let (o, p1) ← setup.transfers.Pair.impl.receiving p
    let r ← moulin_mpc.error.due o
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue val =>
      let (choices, strings1) := val
      let v ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) choices
      let s := alloc.vec.Vec.deref v
      let v1 ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          U8.Insts.ZeroizeDefaultIsZeroes) strings1
      let s1 := alloc.vec.Vec.deref v1
      let s2 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) inner
          { start := cut }
      let r1 ←
        setup.rows.hold shape self.channel.sid
          (Array.make 2#usize [ j, self.pairs.place ]) s s1 s2
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val1 =>
        let (_, index_mut_back1) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
            (Option columns.Verifier)) self.holding k
        let i2 ← self.round + 1#usize
        if i2 < setup.shape.TOSS
        then
          let v2 := index_mut_back p1
          let v3 := index_mut_back1 (some val1)
          let i3 ← self.round + 1#usize
          let s3 ←
            core.slice.index.Slice.index
              (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) inner
              { «end» := cut }
          let (r2, self1) ←
            setup.Run.toward moulin_mpcengineEngineInst
              { self with ends := v2, holding := v3 } shape k i3 s3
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
                Unit (core.convert.FromSame error.Abort) residual
            ok (r3, self1, out)
        else
          let v2 := index_mut_back p1
          let v3 := index_mut_back1 (some val1)
          ok (core.result.Result.Ok (),
            { self with ends := v2, holding := v3 }, out)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Abort) residual
        let v2 := index_mut_back p1
        ok (r2, { self with ends := v2 }, out)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Unit error.Abort.Insts.CoreConvertFromAbort residual
      let v := index_mut_back p1
      ok (r1, { self with ends := v }, out)
  else
    let i2 ← self.round + 1#usize
    if i2 < setup.shape.TOSS
    then
      let i3 ← self.round + 1#usize
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) inner
          { «end» := cut }
      let (r, self1) ←
        setup.Run.toward moulin_mpcengineEngineInst self shape k i3 s
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let s1 := alloc.vec.Vec.deref val
        let out1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
        ok (core.result.Result.Ok (), self1, out1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            Unit (core.convert.FromSame error.Abort) residual
        ok (r1, self1, out)
    else ok (core.result.Result.Ok (), self, out)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.linked_loop0.body
  (round : Std.Usize) (sid : Array Std.U8 64#usize)
  (digest : Array Std.U8 64#usize) (v : alloc.vec.Vec Std.Usize)
  (own : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (reply : Slice Std.U8)
  (iter : core.ops.range.Range Std.Usize) («at» : Std.Usize)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize ×
    (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))) (alloc.vec.Vec
    (zeroize.Zeroizing (alloc.vec.Vec Std.U8))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done opened)
  | some k =>
    let j ← setup.rows.partner own k
    let i2 ←
      setup.shape.Shape.linked { form := f, threshold := i, parties := i1 }
        round j own
    let «end» ← «at» + i2
    if «end» = «at»
    then
      let z1 ←
        zeroize.Zeroizing.new (alloc.vec.Vec.Insts.ZeroizeZeroize
          (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes))
          (alloc.vec.Vec.new Std.U8)
      let opened1 ← alloc.vec.Vec.push opened z1
      ok (cont (iter1, «end», opened1))
    else
      let i3 ← lift (UScalar.cast .U8 round)
      let s ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) reply
          { start := «at», «end» }
      let o1 ←
        setup.links.open { set := v, place := own, keys := z } sid digest j i3
          s
      match o1 with
      | none => ok (cont (iter1, «end», opened))
      | some inner =>
        let opened1 ← alloc.vec.Vec.push opened inner
        ok (cont (iter1, «end», opened1))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.linked_loop0
  (iter : core.ops.range.Range Std.Usize) (round : Std.Usize)
  (sid : Array Std.U8 64#usize) (digest : Array Std.U8 64#usize)
  (v : alloc.vec.Vec Std.Usize) (own : Std.Usize)
  (z : zeroize.Zeroizing (alloc.vec.Vec (Array Std.U8 32#usize)))
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (reply : Slice Std.U8)
  («at» : Std.Usize)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8))) :
  Result (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  := do
  loop
    (fun (iter1, at1, opened1) => setup.Run.linked_loop0.body round sid digest
      v own z f i i1 reply iter1 at1 opened1)
    (iter, «at», opened)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop body 1:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.linked_loop1.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (out : alloc.vec.Vec Std.U8) (passed : core.result.Result Unit error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (setup.Run E) ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit error.Abort)) ((setup.Run
    E) × (alloc.vec.Vec Std.U8) × (core.result.Result Unit error.Abort)))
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
        setup.Run.answer moulin_mpcengineEngineInst self
          { form := f, threshold := i, parties := i1 } k s out
      ok (cont (iter1, self1, out1, passed1))
    else ok (cont (iter1, self, out, passed))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop 1:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.linked_loop1
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8) (passed : core.result.Result Unit error.Abort) :
  Result ((setup.Run E) × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    error.Abort))
  := do
  loop
    (fun (iter1, self1, out1, passed1) => setup.Run.linked_loop1.body
      moulin_mpcengineEngineInst f i i1 opened iter1 self1 out1 passed1)
    (iter, self, out, passed)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop body 2:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.linked_loop2.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (held : core.result.Result Unit error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (setup.Run E) ×
    (core.result.Result Unit error.Abort)) ((setup.Run E) × (core.result.Result
    Unit error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, held))
  | some k =>
    let b ← core.result.Result.is_ok held
    if b
    then
      let (held1, self1) ← setup.Run.gather moulin_mpcengineEngineInst self k
      ok (cont (iter1, self1, held1))
    else ok (cont (iter1, self, held))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop 2:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.linked_loop2
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (held : core.result.Result Unit error.Abort) :
  Result ((setup.Run E) × (core.result.Result Unit error.Abort))
  := do
  loop
    (fun (iter1, self1, held1) => setup.Run.linked_loop2.body
      moulin_mpcengineEngineInst iter1 self1 held1)
    (iter, self, held)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop body 3:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.linked_loop3.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (out : alloc.vec.Vec Std.U8) (passed : core.result.Result Unit error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (setup.Run E) ×
    (alloc.vec.Vec Std.U8) × (core.result.Result Unit error.Abort)) ((setup.Run
    E) × (alloc.vec.Vec Std.U8) × (core.result.Result Unit error.Abort)))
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
        setup.Run.answer moulin_mpcengineEngineInst self
          { form := f, threshold := i, parties := i1 } k s out
      ok (cont (iter1, self1, out1, passed1))
    else ok (cont (iter1, self, out, passed))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop 3:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.linked_loop3
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (opened : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  (out : alloc.vec.Vec Std.U8) (passed : core.result.Result Unit error.Abort) :
  Result ((setup.Run E) × (alloc.vec.Vec Std.U8) × (core.result.Result Unit
    error.Abort))
  := do
  loop
    (fun (iter1, self1, out1, passed1) => setup.Run.linked_loop3.body
      moulin_mpcengineEngineInst f i i1 opened iter1 self1 out1 passed1)
    (iter, self, out, passed)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop body 4:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.linked_loop4.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (held : core.result.Result Unit error.Abort) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (setup.Run E) ×
    (core.result.Result Unit error.Abort)) ((setup.Run E) × (core.result.Result
    Unit error.Abort)))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (self, held))
  | some k =>
    let b ← core.result.Result.is_ok held
    if b
    then
      let (held1, self1) ← setup.Run.gather moulin_mpcengineEngineInst self k
      ok (cont (iter1, self1, held1))
    else ok (cont (iter1, self, held))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]: loop 4:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.linked_loop4
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (held : core.result.Result Unit error.Abort) :
  Result ((setup.Run E) × (core.result.Result Unit error.Abort))
  := do
  loop
    (fun (iter1, self1, held1) => setup.Run.linked_loop4.body
      moulin_mpcengineEngineInst iter1 self1 held1)
    (iter, self, held)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::linked]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.linked
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape) (reply : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
  := do
  let «at» ← setup.summed shape self.round self.pairs.place
  let i ← shape.parties - 1#usize
  let opened ←
    setup.Run.linked_loop0 { start := 0#usize, «end» := i } self.round
      self.channel.sid self.channel.digest self.pairs.set self.pairs.place
      self.pairs.keys shape.form shape.threshold shape.parties reply «at»
      (alloc.vec.Vec.new (zeroize.Zeroizing (alloc.vec.Vec Std.U8)))
  let i1 := alloc.vec.Vec.len opened
  let i2 ← shape.parties - 1#usize
  let r ← error.check error.Abort.Tag (i1 = i2)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if self.round = setup.shape.DEAL
    then
      let (v, deref_mut_back) ←
        moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut
          (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
          zq.Zq.Insts.ZeroizeDefaultIsZeroes) self.share
      let (s, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v)
      let i3 ← setup.summed shape self.round self.pairs.place
      let s1 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := i3 }
      let (r1, s2) ← setup.share.dealt shape s s1
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let v1 := deref_mut_back1 s2
        let s3 := deref_mut_back v1
        let v2 ←
          moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            zq.Zq.Insts.ZeroizeDefaultIsZeroes) s3
        let i4 ← params.Form.keyed shape.form
        let s4 ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice
            zq.Zq) v2 { «end» := i4 }
        let v3 ← alloc.slice.Slice.to_vec zq.Zq.Insts.CoreCloneClone s4
        let s5 ←
          moulin_core.secret.Secret.new
            (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
            zq.Zq.Insts.ZeroizeDefaultIsZeroes) v3
        let o ← core.option.Option.as_ref self.draws
        let r2 ← moulin_mpc.error.due o
        let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
        match cf2 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          let o1 ← core.option.Option.as_ref self.row
          let r3 ← moulin_mpc.error.due o1
          let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
          match cf3 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let v4 ←
              moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
                (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
                zq.Zq.Insts.ZeroizeDefaultIsZeroes) s5
            let s6 := alloc.vec.Vec.deref v4
            let o2 ←
              setup.rows.Own.new shape self.pairs val self.channel.digest s6
                val1
            let i5 ← shape.parties - 1#usize
            let (self1, out, passed) ←
              setup.Run.linked_loop1 moulin_mpcengineEngineInst
                { start := 0#usize, «end» := i5 }
                { self with share := s3, tied := s5, own := (some o2) }
                shape.form shape.threshold shape.parties opened
                (alloc.vec.Vec.new Std.U8) (core.result.Result.Ok ())
            let cf4 ← core.result.Result.Insts.CoreOpsTry.branch passed
            match cf4 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let i6 ← self.round + 1#usize
              if i6 < setup.shape.TOSS
              then
                let s7 := alloc.vec.Vec.deref out
                ct.open_slice core.marker.CopyU8 s7
                ok (core.result.Result.Ok out, self1)
              else
                let i7 ← shape.parties - 1#usize
                let (self2, held) ←
                  setup.Run.linked_loop2 moulin_mpcengineEngineInst
                    { start := 0#usize, «end» := i7 }
                    {
                      self1
                        with
                        ends := (alloc.vec.Vec.new setup.transfers.Pair)
                    } (core.result.Result.Ok ())
                let cf5 ← core.result.Result.Insts.CoreOpsTry.branch held
                match cf5 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let v5 ← moulin_mpc.toss.Tosses.opening self2.tosses 4#u8
                  let y ←
                    lift (Std.Array.to_slice (Array.make 1#usize [ v5 ] : Array
                      (alloc.vec.Vec Std.U8) 1#usize))
                  let ret := alloc.slice.Slice.into_vec y
                  setup.Run.send moulin_mpcengineEngineInst self2
                    setup.shape.TOSS ret
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r4 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      (alloc.vec.Vec Std.U8) (core.convert.FromSame
                      error.Abort) residual
                  ok (r4, self2)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r4 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                  residual
              ok (r4, self1)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r4 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
                residual
            ok (r4, { self with share := s3, tied := s5 })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r3 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
              residual
          ok (r3, { self with share := s3, tied := s5 })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        let v1 := deref_mut_back1 s2
        let s3 := deref_mut_back v1
        ok (r2, { self with share := s3 })
    else
      let i3 ← shape.parties - 1#usize
      let (self1, out, passed) ←
        setup.Run.linked_loop3 moulin_mpcengineEngineInst
          { start := 0#usize, «end» := i3 } self shape.form shape.threshold
          shape.parties opened (alloc.vec.Vec.new Std.U8)
          (core.result.Result.Ok ())
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch passed
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let i4 ← self.round + 1#usize
        if i4 < setup.shape.TOSS
        then
          let s := alloc.vec.Vec.deref out
          ct.open_slice core.marker.CopyU8 s
          ok (core.result.Result.Ok out, self1)
        else
          let i5 ← shape.parties - 1#usize
          let (self2, held) ←
            setup.Run.linked_loop4 moulin_mpcengineEngineInst
              { start := 0#usize, «end» := i5 }
              { self1 with ends := (alloc.vec.Vec.new setup.transfers.Pair) }
              (core.result.Result.Ok ())
          let cf2 ← core.result.Result.Insts.CoreOpsTry.branch held
          match cf2 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let v ← moulin_mpc.toss.Tosses.opening self2.tosses 4#u8
            let y ←
              lift (Std.Array.to_slice (Array.make 1#usize [ v ] : Array
                (alloc.vec.Vec Std.U8) 1#usize))
            let ret := alloc.slice.Slice.into_vec y
            setup.Run.send moulin_mpcengineEngineInst self2 setup.shape.TOSS
              ret
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r1 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
                residual
            ok (r1, self2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r1, self1)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::deal]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.deal_loop0.body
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

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::deal]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.deal_loop0
  (iter : core.ops.range.Range Std.Usize)
  (s : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :
  Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  := do
  loop
    (fun (iter1, values1) => setup.Run.deal_loop0.body s iter1 values1)
    (iter, values)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::deal]: loop body 1:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.deal_loop1.body
  (a : Array Std.U8 64#usize) (own : Std.Usize) (f : params.Form)
  (i : Std.Usize) (i1 : Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (draws1 : draws.Draws) (iter : core.ops.range.Range Std.Usize)
  (v : alloc.vec.Vec setup.transfers.Pair)
  (v1 : alloc.vec.Vec (Option columns.Prover))
  (v2 : alloc.vec.Vec (Option columns.Verifier)) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (alloc.vec.Vec
    setup.transfers.Pair) × (alloc.vec.Vec (Option columns.Prover)) ×
    (alloc.vec.Vec (Option columns.Verifier))) ((alloc.vec.Vec
    setup.transfers.Pair) × (alloc.vec.Vec (Option columns.Prover)) ×
    (alloc.vec.Vec (Option columns.Verifier))))
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done (v, v1, v2))
  | some k =>
    let j ← setup.rows.partner own k
    let v3 ←
      moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref
        (moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe
        moulin_core.field.Fp.Insts.ZeroizeDefaultIsZeroes) values
    let s := alloc.vec.Vec.deref v3
    let handed ←
      setup.share.of_pair { form := f, threshold := i, parties := i1 } draws1
        own j s
    let i2 ←
      setup.shape.Shape.transfers { form := f, threshold := i, parties := i1 }
    let p ← setup.transfers.Pair.new a own j handed i2
    let v4 ← alloc.vec.Vec.push v p
    let v5 ← alloc.vec.Vec.push v1 none
    let v6 ← alloc.vec.Vec.push v2 none
    ok (cont (iter1, v4, v5, v6))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::deal]: loop 1:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.deal_loop1
  (iter : core.ops.range.Range Std.Usize) (a : Array Std.U8 64#usize)
  (own : Std.Usize) (v : alloc.vec.Vec setup.transfers.Pair)
  (v1 : alloc.vec.Vec (Option columns.Prover))
  (v2 : alloc.vec.Vec (Option columns.Verifier)) (f : params.Form)
  (i : Std.Usize) (i1 : Std.Usize)
  (values : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  (draws1 : draws.Draws) :
  Result ((alloc.vec.Vec setup.transfers.Pair) × (alloc.vec.Vec (Option
    columns.Prover)) × (alloc.vec.Vec (Option columns.Verifier)))
  := do
  loop
    (fun (iter1, v3, v4, v5) => setup.Run.deal_loop1.body a own f i i1 values
      draws1 iter1 v3 v4 v5)
    (iter, v, v1, v2)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::deal]: loop body 2:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.deal_loop2.body
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (out : alloc.vec.Vec Std.U8) :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × (setup.Run E) ×
    (alloc.vec.Vec Std.U8)) ((core.result.Result (alloc.vec.Vec Std.U8)
    error.Abort) × (setup.Run E)))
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
          (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
      ok (done (r1, self1))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::deal]: loop 2:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.deal_loop2
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (iter : core.ops.range.Range Std.Usize) (self : setup.Run E)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize)
  (out : alloc.vec.Vec Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
  := do
  loop
    (fun (iter1, self1, out1) => setup.Run.deal_loop2.body
      moulin_mpcengineEngineInst f i i1 iter1 self1 out1)
    (iter, self, out)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::deal]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.deal
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) (sums : Slice Std.U8) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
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
  let r ← error.check error.Abort.Form b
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
      let v7 := alloc.vec.Vec.with_capacity setup.transfers.Pair i2
      let i3 ← shape.parties - 1#usize
      let (v8, v9, v10) ←
        setup.Run.deal_loop1 { start := 0#usize, «end» := i3 } self.channel.sid
          self.pairs.place v7 self.proving self.holding shape.form
          shape.threshold shape.parties values2 val
      let i4 ← shape.parties - 1#usize
      setup.Run.deal_loop2 moulin_mpcengineEngineInst
        { start := 0#usize, «end» := i4 }
        {
          self
            with
            tosses := t,
            rest := s3,
            w := s4,
            share,
            ends := v8,
            proving := v9,
            holding := v10
        } shape.form shape.threshold shape.parties out
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
          residual
      ok (r2, { self with tosses := t, rest := s3, w := s4, share })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::hand_over]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.hand_over
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (shape : setup.shape.Shape) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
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
      let (beside, rest) ←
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
        let s := alloc.vec.Vec.deref beside
        let val3 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 val2 s
        let s1 := alloc.vec.Vec.deref val3
        ct.open_slice core.marker.CopyU8 s1
        ok (core.result.Result.Ok val3, self1)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r3 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
        ok (r3, self1)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
          residual
      ok (r2, { self with kept := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { self with kept := o1 })

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::engine]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.engine
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (crs : moulin_mpc.crs.Crs) (shape : setup.shape.Shape)
  (landed : moulin_mpc.channel.Landed) :
  Result ((core.result.Result (alloc.vec.Vec Std.U8) error.Abort) × (setup.Run
    E))
  := do
  let s := alloc.vec.Vec.deref self.channel.parties.signers
  let l ← moulin_mpc.prep.Prep.impl.layout moulin_mpcengineEngineInst self.prep
  let held ← moulin_mpc.crs.Crs.holds crs self.channel.crs_seed s l
  let r ← error.check error.Abort.Task held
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
      let d ← draws.Draws.new a self.channel.sid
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
              (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
              residual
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
            (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
            residual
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
            (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
            residual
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
            (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
            residual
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
              (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort)
              residual
          ok (r3, { self with prep := { p with program := p1 } })
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
            residual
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
                (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
                residual
            ok (r3,
              { self with coins := c, prep := p1, made := o1, kept := (some k)
              })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
              residual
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
              (alloc.vec.Vec Std.U8) error.Abort.Insts.CoreConvertFromAbort
              residual
          ok (r2, { self with coins := c, prep := p })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Std.U8) (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::take]: loop body 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop_body]
def _root_.glaze_lasting.setup.Run.take_loop.body
  (round : Std.Usize) (own : Std.Usize) (f : params.Form) (i : Std.Usize)
  (i1 : Std.Usize) (iter : core.ops.range.Range Std.Usize) (beside : Std.Usize)
  :
  Result (ControlFlow ((core.ops.range.Range Std.Usize) × Std.Usize) Std.Usize)
  := do
  let (o, iter1) ←
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter
  match o with
  | none => ok (done beside)
  | some k =>
    let i2 ← setup.rows.partner own k
    let i3 ←
      setup.shape.Shape.linked { form := f, threshold := i, parties := i1 }
        round i2 own
    let beside1 ← beside + i3
    ok (cont (iter1, beside1))

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::take]: loop 0:
    Source: 'glaze/lasting/src/setup.rs' -/
@[rust_loop]
def _root_.glaze_lasting.setup.Run.take_loop
  (iter : core.ops.range.Range Std.Usize) (round : Std.Usize) (own : Std.Usize)
  (f : params.Form) (i : Std.Usize) (i1 : Std.Usize) (beside : Std.Usize) :
  Result Std.Usize
  := do
  loop
    (fun (iter1, beside1) => setup.Run.take_loop.body round own f i i1 iter1
      beside1)
    (iter, beside)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Run<E>}::take]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Run.take
  {E : Type} (moulin_mpcengineEngineInst : moulin_mpc.engine.Engine E)
  (self : setup.Run E) (crs : moulin_mpc.crs.Crs) (reply : Slice Std.U8) :
  Result ((core.result.Result setup.Step error.Abort) × (setup.Run E))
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
  let beside ← setup.summed shape self.round self.pairs.place
  let i2 ← shape.parties - 1#usize
  let beside1 ←
    setup.Run.take_loop { start := 0#usize, «end» := i2 } self.round
      self.pairs.place shape.form shape.threshold shape.parties beside
  let i3 := Slice.len reply
  let i4 ← cut + beside1
  let r ← error.check error.Abort.Form (i3 = i4)
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    if setup.shape.DEAL <= self.round
    then
      if self.round < setup.shape.TOSS
      then
        let (r1, self1) ←
          setup.Run.linked moulin_mpcengineEngineInst self shape reply
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (setup.Step.Send val), self1)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              setup.Step (core.convert.FromSame error.Abort) residual
          ok (r2, self1)
      else
        let s4 ←
          core.slice.index.Slice.index
            (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
            { «end» := cut }
        let (r1, c) ← moulin_mpc.channel.Channel.receive self.channel s4
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val =>
          if 0#usize <= self.round
          then
            if self.round < 9#usize
            then
              let (r2, self1) ←
                setup.Run.engine moulin_mpcengineEngineInst
                  { self with channel := c } crs shape val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            else
              match self.round.val with
              | 9 =>
                let (r2, self1) ←
                  setup.Run.hand_over moulin_mpcengineEngineInst
                    { self with channel := c } shape
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  ok (core.result.Result.Ok (setup.Step.Send val1), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame error.Abort) residual
                  ok (r3, self1)
              | 10 =>
                let s5 ←
                  core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
                    reply { start := cut }
                let (r2, self1) ←
                  setup.Run.deal moulin_mpcengineEngineInst
                    { self with channel := c } shape val s5
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  ok (core.result.Result.Ok (setup.Step.Send val1), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame error.Abort) residual
                  ok (r3, self1)
              | 19 =>
                let (r2, self1) ←
                  setup.Run.claim moulin_mpcengineEngineInst
                    { self with channel := c } shape val
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  ok (core.result.Result.Ok (setup.Step.Send val1), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame error.Abort) residual
                  ok (r3, self1)
              | 20 =>
                let (r2, self1) ←
                  setup.Run.claimed moulin_mpcengineEngineInst
                    { self with channel := c } shape self.channel.digest val
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  ok (core.result.Result.Ok (setup.Step.Send val1), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame error.Abort) residual
                  ok (r3, self1)
              | 21 =>
                let (r2, self1) ←
                  setup.Run.tie moulin_mpcengineEngineInst
                    { self with channel := c } shape val
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  ok (core.result.Result.Ok (setup.Step.Send val1), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame error.Abort) residual
                  ok (r3, self1)
              | 22 =>
                let (r2, self1) ←
                  setup.Run.impl.tied moulin_mpcengineEngineInst
                    { self with channel := c } shape self.channel.digest val
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue val1 =>
                  ok (core.result.Result.Ok (setup.Step.Send val1), self1)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      setup.Step (core.convert.FromSame error.Abort) residual
                  ok (r3, self1)
              | _ =>
                setup.Run.store moulin_mpcengineEngineInst
                  { self with channel := c } shape val
          else
            match self.round.val with
            | 9 =>
              let (r2, self1) ←
                setup.Run.hand_over moulin_mpcengineEngineInst
                  { self with channel := c } shape
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 10 =>
              let s5 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                  { start := cut }
              let (r2, self1) ←
                setup.Run.deal moulin_mpcengineEngineInst
                  { self with channel := c } shape val s5
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 19 =>
              let (r2, self1) ←
                setup.Run.claim moulin_mpcengineEngineInst
                  { self with channel := c } shape val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 20 =>
              let (r2, self1) ←
                setup.Run.claimed moulin_mpcengineEngineInst
                  { self with channel := c } shape self.channel.digest val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 21 =>
              let (r2, self1) ←
                setup.Run.tie moulin_mpcengineEngineInst
                  { self with channel := c } shape val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 22 =>
              let (r2, self1) ←
                setup.Run.impl.tied moulin_mpcengineEngineInst
                  { self with channel := c } shape self.channel.digest val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | _ =>
              setup.Run.store moulin_mpcengineEngineInst
                { self with channel := c } shape val
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              setup.Step error.Abort.Insts.CoreConvertFromAbort residual
          ok (r2, { self with channel := c })
    else
      let s4 ←
        core.slice.index.Slice.index
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) reply
          { «end» := cut }
      let (r1, c) ← moulin_mpc.channel.Channel.receive self.channel s4
      let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf1 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if 0#usize <= self.round
        then
          if self.round < 9#usize
          then
            let (r2, self1) ←
              setup.Run.engine moulin_mpcengineEngineInst
                { self with channel := c } crs shape val
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (setup.Step.Send val1), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame error.Abort) residual
              ok (r3, self1)
          else
            match self.round.val with
            | 9 =>
              let (r2, self1) ←
                setup.Run.hand_over moulin_mpcengineEngineInst
                  { self with channel := c } shape
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 10 =>
              let s5 ←
                core.slice.index.Slice.index
                  (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                  { start := cut }
              let (r2, self1) ←
                setup.Run.deal moulin_mpcengineEngineInst
                  { self with channel := c } shape val s5
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 19 =>
              let (r2, self1) ←
                setup.Run.claim moulin_mpcengineEngineInst
                  { self with channel := c } shape val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 20 =>
              let (r2, self1) ←
                setup.Run.claimed moulin_mpcengineEngineInst
                  { self with channel := c } shape self.channel.digest val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 21 =>
              let (r2, self1) ←
                setup.Run.tie moulin_mpcengineEngineInst
                  { self with channel := c } shape val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | 22 =>
              let (r2, self1) ←
                setup.Run.impl.tied moulin_mpcengineEngineInst
                  { self with channel := c } shape self.channel.digest val
              let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
              match cf2 with
              | core.ops.control_flow.ControlFlow.Continue val1 =>
                ok (core.result.Result.Ok (setup.Step.Send val1), self1)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r3 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    setup.Step (core.convert.FromSame error.Abort) residual
                ok (r3, self1)
            | _ =>
              setup.Run.store moulin_mpcengineEngineInst
                { self with channel := c } shape val
        else
          match self.round.val with
          | 9 =>
            let (r2, self1) ←
              setup.Run.hand_over moulin_mpcengineEngineInst
                { self with channel := c } shape
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (setup.Step.Send val1), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame error.Abort) residual
              ok (r3, self1)
          | 10 =>
            let s5 ←
              core.slice.index.Slice.index
                (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) reply
                { start := cut }
            let (r2, self1) ←
              setup.Run.deal moulin_mpcengineEngineInst
                { self with channel := c } shape val s5
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (setup.Step.Send val1), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame error.Abort) residual
              ok (r3, self1)
          | 19 =>
            let (r2, self1) ←
              setup.Run.claim moulin_mpcengineEngineInst
                { self with channel := c } shape val
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (setup.Step.Send val1), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame error.Abort) residual
              ok (r3, self1)
          | 20 =>
            let (r2, self1) ←
              setup.Run.claimed moulin_mpcengineEngineInst
                { self with channel := c } shape self.channel.digest val
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (setup.Step.Send val1), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame error.Abort) residual
              ok (r3, self1)
          | 21 =>
            let (r2, self1) ←
              setup.Run.tie moulin_mpcengineEngineInst
                { self with channel := c } shape val
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (setup.Step.Send val1), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame error.Abort) residual
              ok (r3, self1)
          | 22 =>
            let (r2, self1) ←
              setup.Run.impl.tied moulin_mpcengineEngineInst
                { self with channel := c } shape self.channel.digest val
            let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
            match cf2 with
            | core.ops.control_flow.ControlFlow.Continue val1 =>
              ok (core.result.Result.Ok (setup.Step.Send val1), self1)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r3 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  setup.Step (core.convert.FromSame error.Abort) residual
              ok (r3, self1)
          | _ =>
            setup.Run.store moulin_mpcengineEngineInst
              { self with channel := c } shape val
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r2 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            setup.Step error.Abort.Insts.CoreConvertFromAbort residual
        ok (r2, { self with channel := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        setup.Step (core.convert.FromSame error.Abort) residual
    ok (r1, self)

/-- [glaze_lasting::setup::{glaze_lasting::setup::Party<E>}::round]:
    Source: 'glaze/lasting/src/setup.rs' -/
def _root_.glaze_lasting.setup.Party.round
  {E : Type} (AllowedInst : setup.Allowed E) (self : setup.Party E)
  (crs : moulin_mpc.crs.Crs) (reply : Slice Std.U8) :
  Result ((core.result.Result setup.Step error.Abort) × (setup.Party E))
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
          setup.Step (core.convert.FromSame error.Abort) residual
      ok (r2, { run := o1 })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        setup.Step error.Abort.Insts.CoreConvertFromAbort residual
    ok (r1, { run := o1 })

end glaze_lasting
