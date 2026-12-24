import Rust.MoulinMajorityFull.Funs.Key
import Rust.Std.DefaultsSpec
open moulin_majority_full.circuit moulin_majority_full.key moulin_majority_full.params moulin_majority_full.prep moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result moulin_majority_full

def afterSquares {R : Type} (prepRunningInst : prep.Running R) (party1 : R) (program4 : program.Program)
    («class» : Params) : Result ((core.result.Result key.Outputs End) × R × program.Program) := do
  let (fourth, program5) ← round4 program4
  key.afresh
  let (r2, party2, program6) ← reveal prepRunningInst party1 program5
  let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
  match cf2 with
  | core.ops.control_flow.ControlFlow.Continue _ =>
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
        let s2 := alloc.vec.Vec.deref cubes1
        let ((tied, half), program9, bounds1) ←
          key.round6 program8 fourth s2 «class» bounds
        key.afresh
        let (r5, party4, program10) ←
          reveal prepRunningInst party3 program9
        let cf5 ← core.result.Result.Insts.CoreOpsTry.branch r5
        match cf5 with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let ((primed, sum_of_squares), program11) ←
            key.round7 program10 half «class»
          key.afresh
          let (r6, party5, program12, bounds2) ←
            levels prepRunningInst party4 program11 bounds1 0#usize
              true
          let cf6 ← core.result.Result.Insts.CoreOpsTry.branch r6
          match cf6 with
          | core.ops.control_flow.ControlFlow.Continue _ =>
            let (shown, program13) ← key.results program12 bounds2
            let (r7, party6, program14) ←
              reveal prepRunningInst party5 program13
            let cf7 ← core.result.Result.Insts.CoreOpsTry.branch r7
            match cf7 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              let s3 ← Program.revealed program14 shown
              let good ←
                alloc.slice.Slice.to_vec field.Fp.Insts.CoreCloneClone s3
              let s4 := alloc.vec.Vec.deref good
              let b1 ← key.all_bits s4
              let r8 ← check_bits b1
              let cf8 ← core.result.Result.Insts.CoreOpsTry.branch r8
              match cf8 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let s5 := alloc.vec.Vec.deref good
                let r9 ← key.two_good s5
                let cf9 ← core.result.Result.Insts.CoreOpsTry.branch r9
                match cf9 with
                | core.ops.control_flow.ControlFlow.Continue val =>
                  let s6 := alloc.vec.Vec.deref fourth.candidates
                  let (shown1, program15) ←
                    round11 program14 primed sum_of_squares s6 val
                  let (r10, party7, program16) ←
                    reveal prepRunningInst party6 program15
                  let cf10 ← core.result.Result.Insts.CoreOpsTry.branch r10
                  match cf10 with
                  | core.ops.control_flow.ControlFlow.Continue _ =>
                    let s7 ← Program.revealed program16 shown1
                    let o ←
                      alloc.slice.Slice.to_vec
                        field.Fp.Insts.CoreCloneClone s7
                    let s8 := alloc.vec.Vec.deref o
                    let (tests, program17) ←
                      key.pushes program16 fourth val s8 «class»
                    let (r11, party8, program18, tests1) ←
                      levels prepRunningInst party7 program17 tests
                        1#usize false
                    let cf11 ←
                      core.result.Result.Insts.CoreOpsTry.branch r11
                    match cf11 with
                    | core.ops.control_flow.ControlFlow.Continue _ =>
                      let s9 := alloc.vec.Vec.deref o
                      let (bits, program19) ←
                        key.capped program18 tests1 s9 «class»
                      key.afresh
                      let (r12, party9, program20) ←
                        reveal prepRunningInst party8 program19
                      let cf12 ←
                        core.result.Result.Insts.CoreOpsTry.branch r12
                      match cf12 with
                      | core.ops.control_flow.ControlFlow.Continue _ =>
                        ok (core.result.Result.Ok { tied, half, bits },
                          party9, program20)
                      | core.ops.control_flow.ControlFlow.Break residual =>
                        let r13 ←
                          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                            key.Outputs (core.convert.FromSame End)
                            residual
                        ok (r13, party9, program20)
                    | core.ops.control_flow.ControlFlow.Break residual =>
                      let r12 ←
                        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                          key.Outputs (core.convert.FromSame End) residual
                      ok (r12, party8, program18)
                  | core.ops.control_flow.ControlFlow.Break residual =>
                    let r11 ←
                      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                        key.Outputs (core.convert.FromSame End) residual
                    ok (r11, party7, program16)
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r10 ←
                    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                      key.Outputs (core.convert.FromSame End) residual
                  ok (r10, party6, program14)
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r9 ←
                  core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                    key.Outputs (core.convert.FromSame End) residual
                ok (r9, party6, program14)
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r8 ←
                core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                  key.Outputs (core.convert.FromSame End) residual
              ok (r8, party6, program14)
          | core.ops.control_flow.ControlFlow.Break residual =>
            let r7 ←
              core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
                key.Outputs (core.convert.FromSame End) residual
            ok (r7, party5, program12)
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r6 ←
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
              key.Outputs (core.convert.FromSame End) residual
          ok (r6, party4, program10)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r5 ←
          core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            key.Outputs (core.convert.FromSame End) residual
        ok (r5, party3, program8)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r4 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
      ok (r4, party3, program8)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r3 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r3, party2, program6)

theorem run_on_eq {R : Type} (prepRunningInst : prep.Running R) (party : R) (program1 : program.Program)
    («class» : Params) : key.run_on prepRunningInst party program1 «class» = (do
  let i ← moved.CHECKS + moved.OMEGA
  let (_, program2) ← program.Program.take program1 program.Dealt.Kept i
  let v ← rounds.empty wire.Name.Dealt
  let y ←
    lift (Std.Array.to_slice (Array.make 1#usize [ alloc.vec.Vec.new Std.U8 ] :
      Array (alloc.vec.Vec Std.U8) 1#usize))
  let ret := alloc.slice.Slice.into_vec y
  let (r, party1, program3) ←
    reveal_beside prepRunningInst party program2 v ret
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let (r1, program4) ← program.Program.test_squares program3
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      afterSquares prepRunningInst party1 program4 «class»
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r2 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          key.Outputs (core.convert.FromSame End) residual
      ok (r2, party1, program4)
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        key.Outputs (core.convert.FromSame End) residual
    ok (r1, party1, program3)) := by
  rfl

end Refine.MoulinMajorityFull.Key
