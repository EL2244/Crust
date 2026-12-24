import Refine.MoulinMajorityFull.Proof.KeyRunOnCode
open moulin_majority_full.circuit moulin_majority_full.key moulin_majority_full.params moulin_majority_full.prep moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result moulin_majority_full

def afterEleven {R : Type} (prepRunningInst : prep.Running R) (party6 : R) (program14 : program.Program) (tests1 : circuit.Comparisons) (o : alloc.vec.Vec field.Fp) (fourth : key.Fourth) (tied half : program.Masked) («class» : Params) :
    Result ((core.result.Result key.Outputs End) × R × program.Program) := do
  let s6 := alloc.vec.Vec.deref o
  let (bits, program15) ←
    key.capped program14 tests1 s6 «class»
  key.afresh
  let (r9, party7, program16) ←
    reveal prepRunningInst party6 program15
  let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r9
  match cf9 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    ok (core.result.Result.Ok
      { tied, half, bits },
      party7, program16)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r10 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r10, party7, program16)

def afterTen {R : Type} (prepRunningInst : prep.Running R) (party4 : R) (program10 : program.Program) (val : Aeneas.Std.Array Usize 2#usize) (fourth : key.Fourth) (tied half : program.Masked) (primed sum_of_squares : program.Wires) («class» : Params) :
    Result ((core.result.Result key.Outputs End) × R × program.Program) := do
  let s3 := alloc.vec.Vec.deref fourth.candidates
  let (shown1, program11) ←
    round11 program10 primed sum_of_squares s3 val
  let (r7, party5, program12) ←
    reveal prepRunningInst party4 program11
  let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
  match cf7 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s4 ← Program.revealed program12 shown1
    let o ←
      alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s4
    let s5 := alloc.vec.Vec.deref o
    let (tests, program13) ←
      key.pushes program12 fourth val s5 «class»
    let (r8, party6, program14, tests1) ←
      levels prepRunningInst party5 program13 tests 1#usize
        false
    let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
    match cf8 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      afterEleven prepRunningInst party6 program14 tests1 o fourth tied half «class»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r9 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
      ok (r9, party6, program14)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r8 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r8, party5, program12)

def afterFive {R : Type} (prepRunningInst : prep.Running R) (party3 : R) (program8 : program.Program) (bounds1 : circuit.Comparisons) (fourth : key.Fourth) (tied half : program.Masked) (primed sum_of_squares : program.Wires) («class» : Params) :
    Result ((core.result.Result key.Outputs End) × R × program.Program) := do
  let (shown, program9) ← key.results program8 bounds1
  let (r4, party4, program10) ←
    reveal prepRunningInst party3 program9
  let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
  match cf4 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← Program.revealed program10 shown
    let good ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
    let s1 := alloc.vec.Vec.deref good
    let b ← key.all_bits s1
    let r5 ← check_bits b
    let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
    match cf5 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let s2 := alloc.vec.Vec.deref good
      let r6 ← key.two_good s2
      let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
      match cf6 with
      | core.ops.control_flow.ControlFlow.Continue val =>
        afterTen prepRunningInst party4 program10 val fourth tied half primed sum_of_squares «class»
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r7 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Outputs (core.convert.FromSame End) residual
        ok (r7, party4, program10)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r6 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
      ok (r6, party4, program10)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r5 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r5, party4, program10)

def afterSix {R : Type} (prepRunningInst : prep.Running R) (party4 : R) (program10 : program.Program) (bounds1 : circuit.Comparisons) (fourth : key.Fourth) (tied half : program.Masked) («class» : Params) :
    Result ((core.result.Result key.Outputs End) × R × program.Program) := do
  let ((primed, sum_of_squares), program11) ←
    key.round7 program10 half «class»
  key.afresh
  let (r6, party5, program12, bounds2) ←
    levels prepRunningInst party4 program11 bounds1 0#usize true
  let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
  match cf6 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    afterFive prepRunningInst party5 program12 bounds2 fourth tied half primed sum_of_squares «class»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r, party5, program12)

def afterCubes {R : Type} (prepRunningInst : prep.Running R) (party3 : R) (program8 : program.Program) (bounds : circuit.Comparisons) (fourth : key.Fourth) (cubes1 : alloc.vec.Vec field.Fp) («class» : Params) :
    Result ((core.result.Result key.Outputs End) × R × program.Program) := do
  let s2 := alloc.vec.Vec.deref cubes1
  let ((tied, half), program9, bounds1) ←
    key.round6 program8 fourth s2 «class» bounds
  key.afresh
  let (r5, party4, program10) ← reveal prepRunningInst party3 program9
  let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
  match cf5 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    afterSix prepRunningInst party4 program10 bounds1 fourth tied half «class»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r, party4, program10)

def afterFour {R : Type} (prepRunningInst : prep.Running R) (party2 : R) (program6 : program.Program) (fourth : key.Fourth) («class» : Params) :
    Result ((core.result.Result key.Outputs End) × R × program.Program) := do
  let ((cubes, bounds), program7) ← round5 program6 fourth
  key.afresh
  let (r3, party3, program8) ← reveal prepRunningInst party2 program7
  let cf3 ← core.result.Result.Insts.CoreOpsTry.branch r3
  match cf3 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let s ← Program.revealed program8 cubes
    let cubes1 ← alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s
    let s1 := alloc.vec.Vec.deref cubes1
    let b ← key.none_zero s1
    let r4 ← check_bits b
    let cf4 ← core.result.Result.Insts.CoreOpsTry.branch r4
    match cf4 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      afterCubes prepRunningInst party3 program8 bounds fourth cubes1 «class»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
      ok (r, party3, program8)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r, party3, program8)

theorem afterSquares_eq {R : Type} (prepRunningInst : prep.Running R) (party1 : R) (program4 : program.Program)
    («class» : Params) : afterSquares prepRunningInst party1 program4 «class» = (do
  let (fourth, program5) ← round4 program4
  key.afresh
  let (r2, party2, program6) ← reveal prepRunningInst party1 program5
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    afterFour prepRunningInst party2 program6 fourth «class»
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r3, party2, program6)) := by
  rfl

end Refine.MoulinMajorityFull.Key
