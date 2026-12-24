import Refine.MoulinMajorityFull.Proof.BatchEarlySplit
import Refine.MoulinMajorityFull.Proof.BatchNew
import Refine.MoulinMajorityFull.Proof.IdentifyBase
import Refine.MoulinMajorityFull.Proof.LinkSmall
import Refine.MoulinMajorityFull.Proof.OpenFit
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Refine.MoulinMajorityFull.Proof.WireRounds
open moulin_majority_full.batch moulin_majority_full.link.received moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable [X : MoulinMajority.Rust.Ext] {Self : Type}

def earlyAfterAudit (PreparingInst : batch.Preparing Self) («class» : Params) (tries : Usize)
    (drawn : audit.Drawn) (dy : alloc.vec.Vec field.Fq) (live2 : program.Wires) (circuit1 : batch.Circuit)
    (m : program.Wires) (points1 : dealt.Points) (val2 : Received) (party4 : Self) (program8 : program.Program) :
    Result ((core.result.Result (program.Program × dealt.Points × batch.Outputs) End) × Self) := do
  let images1 ← Received.values field.Fq.Insts.Moulin_majority_fullFieldScalar val2 3#usize
  core.mem.drop val2
  let (r6, party5, program9) ← batch.Circuit.run PreparingInst circuit1 party4 program8 «class» live2 m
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
    let r7 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (program.Program × dealt.Points × batch.Outputs) (core.convert.FromSame End) residual
    ok (r7, party5)

omit X in
theorem earlyAfterFour_ok (I : batch.Preparing Self) (cls : Params) (f0 : Usize) (tries : Usize) (hub : Option CoordinatorPart)
    (drawn : audit.Drawn) (a2 a3 : Std.Array U8 64#usize) (dy : alloc.vec.Vec field.Fq) (lw : program.Wires)
    (circ : batch.Circuit) (mw : program.Wires) (pts : dealt.Points) (val2 : Received) (x : Self)
    (c8 : program.Program) :
    earlyAfterFour I cls f0 tries hub drawn a2 a3 dy lw circ mw pts (.Ok val2) x c8 = (do
      let (r5, x4) ← batch.audited I x hub drawn { params := cls, f := f0, rid := a2, first_salt := a3 } (alloc.vec.Vec.deref dy) val2
      match r5 with
      | .Ok _ => earlyAfterAudit I cls tries drawn dy lw circ mw pts val2 x4 c8
      | .Err e => ok (.Err e, x4)) := by
  unfold earlyAfterFour earlyAfterAudit
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine bind_congr ?_
  rintro ⟨r5, x4⟩
  cases r5
  · simp
    rfl
  · simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

omit X in
theorem earlyAfterFour_err (I : batch.Preparing Self) (cls : Params) (f0 : Usize) (tries : Usize) (hub : Option CoordinatorPart)
    (drawn : audit.Drawn) (a2 a3 : Std.Array U8 64#usize) (dy : alloc.vec.Vec field.Fq) (lw : program.Wires)
    (circ : batch.Circuit) (mw : program.Wires) (pts : dealt.Points) (e : End) (x : Self) (c8 : program.Program) :
    earlyAfterFour I cls f0 tries hub drawn a2 a3 dy lw circ mw pts (.Err e) x c8 = ok (.Err e, x) := by
  simp [earlyAfterFour, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Refine.MoulinMajorityFull.Batch
