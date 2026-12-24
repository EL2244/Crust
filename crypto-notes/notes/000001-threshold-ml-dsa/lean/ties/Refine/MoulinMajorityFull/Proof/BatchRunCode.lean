import Rust.MoulinMajorityFull.Funs.Batch
import Rust.Std.DefaultsSpec
open moulin_majority_full.batch moulin_majority_full.dist moulin_majority_full.ntt moulin_majority_full.params moulin_majority_full.prep
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result ControlFlow moulin_majority_full

def tailRest {P : Type} (I : batch.Preparing P) (starts1 : alloc.vec.Vec Usize) (made1 : alloc.vec.Vec (Option program.Masked))
    (z : batch.Circuit × P × program.Program × core.result.Result Unit End) :
    Result ((core.result.Result (alloc.vec.Vec Revealed) End) × P × program.Program) :=
  let (self2, party2, program8, shown) := z
  do
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch shown
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue _ => do
    let (v, program9) ← batch.Circuit.run_loop4 { start := 0#usize, «end» := alloc.vec.Vec.len self2.coins } self2.coins program8
    let i8 ← CANDIDATES * alloc.vec.Vec.len v
    let (program10, tied1) ← batch.Circuit.run_loop5 { start := 0#usize, «end» := alloc.vec.Vec.len v } v program9
      (alloc.vec.Vec.with_capacity (Option program.Masked) i8)
    let (r1, party3, program11) ← reveal I.openOpenerInst.prepRunningInst party2 program10
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ => do
      let (tries, good) ← batch.Circuit.run_loop6 v program11 starts1 made1 tied1 (alloc.vec.Vec.new Revealed) 0#usize
        (core.result.Result.Ok none)
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch good
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok tries, party3, program11)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
        ok (r2, party3, program11)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
      ok (r2, party3, program11)
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
    ok (r1, party2, program8)

def sixCode {P : Type} (I : batch.Preparing P) (circ1 : batch.Circuit) (cls : Params)
    (nonces : alloc.vec.Vec ((core.ops.range.Range Usize) × program.Wires)) (mw : program.Wires)
    (z : core.result.Result Unit End × P × program.Program) :
    Result ((core.result.Result (alloc.vec.Vec Revealed) End) × P × program.Program) :=
  let (r, party1, program4) := z
  do
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ => do
    let (slots1, program5) ← program4.map mw program.Mapping.Slots
    let i2 ← N * POLYNOMIALS
    let mirrored1 ← batch.Circuit.run_loop1 { start := 0#usize, «end» := N } program5 slots1
      (alloc.vec.Vec.with_capacity program.Wire i2)
    let (mirrored2, program6) ← program5.list mirrored1.deref
    let (program7, starts1, made1) ← batch.Circuit.run_loop2 { start := 0#usize, «end» := alloc.vec.Vec.len circ1.coins }
      program6 cls nonces mirrored2 (alloc.vec.Vec.with_capacity Usize (alloc.vec.Vec.len circ1.coins))
      (alloc.vec.Vec.with_capacity (Option program.Masked) (alloc.vec.Vec.len circ1.coins))
    let (self2, party2, program8, shown) ← batch.Circuit.run_loop3 I circ1 party1 program7 2#usize (core.result.Result.Ok ())
    let cf1 ← core.result.Result.Insts.CoreOpsTry.branch shown
    match cf1 with
    | core.ops.control_flow.ControlFlow.Continue _ => do
      let (v, program9) ← batch.Circuit.run_loop4 { start := 0#usize, «end» := alloc.vec.Vec.len self2.coins } self2.coins program8
      let i8 ← CANDIDATES * alloc.vec.Vec.len v
      let (program10, tied1) ← batch.Circuit.run_loop5 { start := 0#usize, «end» := alloc.vec.Vec.len v } v program9
        (alloc.vec.Vec.with_capacity (Option program.Masked) i8)
      let (r1, party3, program11) ← reveal I.openOpenerInst.prepRunningInst party2 program10
      let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf2 with
      | core.ops.control_flow.ControlFlow.Continue _ => do
        let (tries, good) ← batch.Circuit.run_loop6 v program11 starts1 made1 tied1 (alloc.vec.Vec.new Revealed) 0#usize
          (core.result.Result.Ok none)
        let cf3 ← core.result.Result.Insts.CoreOpsTry.branch good
        match cf3 with
        | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok tries, party3, program11)
        | core.ops.control_flow.ControlFlow.Break residual => do
          let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
          ok (r2, party3, program11)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
        ok (r2, party3, program11)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
      ok (r1, party2, program8)
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
    ok (r1, party1, program4)

def sevenCode {P : Type} (I : batch.Preparing P) (circ2 : batch.Circuit) (starts1 : alloc.vec.Vec Usize)
    (made1 : alloc.vec.Vec (Option program.Masked)) (z : core.result.Result Unit End × P × program.Program) :
    Result ((core.result.Result (alloc.vec.Vec Revealed) End) × P × program.Program) := do
  let x : ControlFlow (batch.Circuit × P × program.Program × Usize × core.result.Result Unit End)
      (batch.Circuit × P × program.Program × core.result.Result Unit End) ← (match z with
    | (shown1, party1, program3) => do
      let r1 ← 2#usize + 1#usize
      ok (cont (circ2, party1, program3, r1, shown1)))
  let (self2, party2, program8, shown) ←
    match x with
    | cont (a', b', c', r', s') => batch.Circuit.run_loop3 I a' b' c' r' s'
    | done x => ok x
  let cf1 ← core.result.Result.Insts.CoreOpsTry.branch shown
  match cf1 with
  | core.ops.control_flow.ControlFlow.Continue _ => do
    let (v, program9) ← batch.Circuit.run_loop4 { start := 0#usize, «end» := alloc.vec.Vec.len self2.coins } self2.coins program8
    let i8 ← CANDIDATES * alloc.vec.Vec.len v
    let (program10, tied1) ← batch.Circuit.run_loop5 { start := 0#usize, «end» := alloc.vec.Vec.len v } v program9
      (alloc.vec.Vec.with_capacity (Option program.Masked) i8)
    let (r1, party3, program11) ← reveal I.openOpenerInst.prepRunningInst party2 program10
    let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r1
    match cf2 with
    | core.ops.control_flow.ControlFlow.Continue _ => do
      let (tries, good) ← batch.Circuit.run_loop6 v program11 starts1 made1 tied1 (alloc.vec.Vec.new Revealed) 0#usize
        (core.result.Result.Ok none)
      let cf3 ← core.result.Result.Insts.CoreOpsTry.branch good
      match cf3 with
      | core.ops.control_flow.ControlFlow.Continue _ => ok (core.result.Result.Ok tries, party3, program11)
      | core.ops.control_flow.ControlFlow.Break residual => do
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
        ok (r2, party3, program11)
    | core.ops.control_flow.ControlFlow.Break residual => do
      let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
      ok (r2, party3, program11)
  | core.ops.control_flow.ControlFlow.Break residual => do
    let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      (alloc.vec.Vec Revealed) (core.convert.FromSame End) residual
    ok (r1, party2, program8)

end Refine.MoulinMajorityFull.Batch
