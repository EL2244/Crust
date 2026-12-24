import Refine.MoulinMajorityFull.Proof.AuditDraw
import Refine.MoulinMajorityFull.Proof.CheckOddFill
import Refine.MoulinMajorityFull.Proof.CircuitHot
import Refine.MoulinMajorityFull.Proof.DealtSpec
import Refine.MoulinMajorityFull.Proof.FieldRootsCode
import Refine.MoulinMajorityFull.Proof.Mixer
import Refine.MoulinMajorityFull.Proof.OnlinePure
import Refine.MoulinMajorityFull.Proof.ProgramNodeAt
import Refine.MoulinMajorityFull.Proof.ProgramRoundWeighLeft
import Refine.MoulinMajorityFull.Proof.WireFieldCalls
import Rust.MoulinMajorityFull.Funs.Batch
open moulin_majority_full.batch moulin_majority_full.dist moulin_majority_full.field.Fq.Insts moulin_majority_full.link.received moulin_majority_full.params moulin_majority_full.prep moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games
variable [X : MoulinMajority.Rust.Ext] {Self : Type}

def round2 (I : prep.Running Self) (party : Self) (tries : Usize) (hub : Option CoordinatorPart) :
    Result (Usize × wire.Field × alloc.vec.Vec wire.Field × alloc.vec.Vec (alloc.vec.Vec U8)) := do
  let i ← 2#usize * tries
  let count ← i * COORDINATES
  let v ← wire.Vector.bytes 64#usize
  let word ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v ])
  let a ← I.quorum party
  let c ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a
  let i1 ← Quorum.count c Side.Old
  let all ← link.TOLD * i1
  let a1 ← I.quorum party
  let c1 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a1
  let i2 ← Quorum.count c1 Side.Dealers
  let dealers ← link.TOLD * i2
  let i3 ← all - link.TOLD
  let v1 ← wire.Vector.bytes i3
  let f ← wire.Field.new wire.Route.Told (Array.make 1#usize [ v1 ])
  let v2 ← wire.Vector.bytes dealers
  let y ← Aeneas.Std.lift (Std.Array.to_slice (Array.make 1#usize [ v2 ] : Array wire.Vector 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let hashes ← wire.Field.with_other_entry f ret
  let fields := alloc.vec.Vec.with_capacity wire.Field 2#usize
  let fields1 ← alloc.vec.Vec.push fields hashes
  let f1 ← wire.Field.Insts.CoreCloneClone.clone word
  let fields2 ← alloc.vec.Vec.push fields1 f1
  let data := alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) 2#usize
  let o ← I.link party
  let v3 ← batch.key_hashes_of o
  let data1 ← alloc.vec.Vec.push data v3
  let v4 ← batch.fresh_of hub 0#usize
  let data2 ← alloc.vec.Vec.push data1 v4
  ok (count, word, fields2, data2)

def earlyAfterFour (PreparingInst : batch.Preparing Self) («class» : Params) (f0 : Usize) (tries : Usize) (hub1 : Option CoordinatorPart)
    (drawn : audit.Drawn) (a2 a3 : Std.Array U8 64#usize) (dy : alloc.vec.Vec field.Fq) (live2 : program.Wires)
    (circuit1 : batch.Circuit) (m : program.Wires) (points1 : dealt.Points)
    (r4 : core.result.Result Received End) (party3 : Self) (program8 : program.Program) :
    Result ((core.result.Result (program.Program × dealt.Points × batch.Outputs) End) × Self) := do
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r4
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue val2 =>
    let s5 := alloc.vec.Vec.deref dy
    let (r5, party4) ←
      batch.audited PreparingInst party3 hub1 drawn
        { params := «class», f := f0, rid := a2, first_salt := a3 } s5 val2
    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf4 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let images1 ←
        Received.values Moulin_majority_fullFieldScalar val2
          3#usize
      core.mem.drop val2
      let (r6, party5, program9) ←
        batch.Circuit.run PreparingInst circuit1 party4 program8 «class»
          live2 m
      let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r6
      match cf5 with
      | core.ops.control_flow.ControlFlow.Continue val3 =>
        let s6 := alloc.vec.Vec.deref drawn.live
        let s7 := alloc.vec.Vec.deref images1
        let s8 := alloc.vec.Vec.deref dy
        let s9 := alloc.vec.Vec.deref val3
        let outputs ← batch.outputs program9 points1 s6 s7 s8 s9 tries
        ok (core.result.Result.Ok (program9, points1, outputs), party5)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (program.Program × dealt.Points × batch.Outputs)
            (core.convert.FromSame End) residual
        ok (r7, party5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r6 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (program.Program × dealt.Points × batch.Outputs)
          (core.convert.FromSame End) residual
      ok (r6, party4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r5 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (program.Program × dealt.Points × batch.Outputs)
        (core.convert.FromSame End) residual
    ok (r5, party3)

def earlyAfterThree (PreparingInst : batch.Preparing Self) («class» : Params) (f0 : Usize) (tries : Usize) (hub1 : Option CoordinatorPart)
    (key1 : Option fips.PublicKey) (a2 a3 : Std.Array U8 64#usize) (cx m : program.Wires) (points1 : dealt.Points)
    (r2 : core.result.Result Received End) (party2 : Self) (program4 : program.Program) :
    Result ((core.result.Result (program.Program × dealt.Points × batch.Outputs) End) × Self) := do
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue val1 =>
    let (r3, program5) ← program.Program.test_squares program4
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r3
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 ← Received.common val1 3#usize
      let drawn ← audit.Drawn.new a2 s2 tries
      let held ← Received.impl.held val1 2#usize
      let i4 := Slice.len held
      let dy ←
        batch.early_loop0 { start := 0#usize, «end» := i4 } held
          (alloc.vec.Vec.new field.Fq)
      core.mem.drop val1
      let i5 := alloc.vec.Vec.len drawn.live
      let live := alloc.vec.Vec.with_capacity program.Wires i5
      let i6 := alloc.vec.Vec.len drawn.live
      let live1 ←
        batch.early_loop1 { start := 0#usize, «end» := i6 } cx drawn.live
          live
      let s3 := alloc.vec.Vec.deref live1
      let (live2, program6) ← program.Program.concat program5 s3
      let (circuit1, program7) ← batch.Circuit.new program6 tries
      let fields6 ← audit.Drawn.fields drawn
      let i7 ← fips.LEN_K
      let i8 ← i7 * tries
      let v8 ← wire.Vector.values_q i8
      let f4 ← wire.Field.new wire.Route.Added (Array.make 1#usize [ v8 ])
      let fields7 ← alloc.vec.Vec.push fields6 f4
      let images ←
        match key1 with
        | none => ok (alloc.vec.Vec.new field.Fq)
        | some key2 =>
          let s4 := alloc.vec.Vec.deref dy
          let s5 := alloc.vec.Vec.deref drawn.live
          batch.images_of key2 s4 s5
      let o2 ← PreparingInst.openOpenerInst.prepRunningInst.link party2
      let data7 ← batch.entries_of o2 drawn «class» points1
      let s4 := alloc.vec.Vec.deref images
      let v9 ← wire.write_values Moulin_majority_fullFieldScalar s4
      let data8 ← alloc.vec.Vec.push data7 v9
      let (r4, party3, program8) ←
        reveal_beside PreparingInst.openOpenerInst.prepRunningInst party2
          program7 fields7 data8
      earlyAfterFour PreparingInst «class» f0 tries hub1 drawn a2 a3 dy live2 circuit1 m points1 r4 party3 program8
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (program.Program × dealt.Points × batch.Outputs)
          (core.convert.FromSame End) residual
      ok (r4, party2)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (program.Program × dealt.Points × batch.Outputs)
        (core.convert.FromSame End) residual
    ok (r3, party2)

def earlyAfterDeal (PreparingInst : batch.Preparing Self) («class» : Params) (tries : Usize) (hub1 : Option CoordinatorPart)
    (key1 : Option fips.PublicKey) (count : Usize) (word : wire.Field)
    (r : core.result.Result (dealt.Points × program.Program × Received) End) (party1 : Self) :
    Result ((core.result.Result (program.Program × dealt.Points × batch.Outputs) End) × Self) := do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue val =>
    let (points1, program1, landed) := val
    let s1 ← Received.common landed 3#usize
    let r1 ←
      core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 s1
    let a3 ←
      core.result.Result.expect core.fmt.DebugTryFromSliceError r1 (Rust.toStr
        "nu has 64 bytes")
    let a4 ← PreparingInst.openOpenerInst.prepRunningInst.quorum party1
    let c2 ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref Global a4
    let a2 ← PreparingInst.openOpenerInst.prepRunningInst.rid party1
    core.mem.drop landed
    let (cx, program2) ← program.Program.take program1 program.Dealt.Kept count
    let (m, program3) ←
      program.Program.take program2 program.Dealt.Kept COORDINATES
    let fields3 ← rounds.empty wire.Name.Dealt
    let v5 ← wire.Vector.values_q count
    let f2 ← wire.Field.new wire.Route.Kept (Array.make 1#usize [ v5 ])
    let f3 ← wire.Field.impl.from f2 Side.Rounders
    let fields4 ← alloc.vec.Vec.push fields3 f3
    let fields5 ← alloc.vec.Vec.push fields4 word
    let data3 := alloc.vec.Vec.with_capacity (alloc.vec.Vec Std.U8) 3#usize
    let data4 ← alloc.vec.Vec.push data3 (alloc.vec.Vec.new Std.U8)
    let o1 ← PreparingInst.openOpenerInst.prepRunningInst.link party1
    let v6 ← batch.field_of o1 { params := «class», f := c2.f, rid := a2, first_salt := a3 } points1 count
    let data5 ← alloc.vec.Vec.push data4 v6
    let v7 ← batch.fresh_of hub1 1#usize
    let data6 ← alloc.vec.Vec.push data5 v7
    let (r2, party2, program4) ←
      reveal_beside PreparingInst.openOpenerInst.prepRunningInst party1
        program3 fields5 data6
    earlyAfterThree PreparingInst «class» c2.f tries hub1 key1 a2 a3 cx m points1 r2 party2 program4
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (program.Program × dealt.Points × batch.Outputs) (core.convert.FromSame
        End) residual
    ok (r1, party1)

theorem early_split (PreparingInst : batch.Preparing Self) (party : Self) (tries : Usize) («class» : Params)
    (hub1 : Option CoordinatorPart) (key1 : Option fips.PublicKey) :
    batch.early PreparingInst party tries «class» hub1 key1 = (do
      let (count, word, more, data) ← round2 PreparingInst.openOpenerInst.prepRunningInst party tries hub1
      let s ← dealt.Sizes.batch tries
      let (r, party1) ← prep.deal PreparingInst.openOpenerInst.prepRunningInst party s more data
      earlyAfterDeal PreparingInst «class» tries hub1 key1 count word r party1) := by
  unfold batch.early round2 earlyAfterDeal earlyAfterThree earlyAfterFour audit.Rounding.of
  simp only [bind_assoc_eq, bind_tc_ok]
  rfl
end Refine.MoulinMajorityFull.Batch
