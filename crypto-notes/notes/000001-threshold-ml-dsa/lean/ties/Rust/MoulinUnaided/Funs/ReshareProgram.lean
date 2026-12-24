-- Written by code/translate.sh from the crate moulin-unaided. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinUnaided.Types
import Rust.MoulinUnaided.Ext
import Rust.MoulinUnaided.Funs.Convert
import Rust.MoulinUnaided.Funs.KeygenProgram
import Rust.MoulinUnaided.Funs.Load
import Rust.MoulinUnaided.Funs.Placement
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_unaided

variable [X : Ext]

/-- [moulin_unaided::reshare::program::{moulin_unaided::reshare::program::ReshareProgram}::new]:
    Source: 'moulin/unaided/src/reshare/program.rs' -/
def _root_.moulin_unaided.reshare.program.ReshareProgram.new
  (program : moulin_mpc.program.Program) (placement1 : placement.Placement) :
  Result (reshare.program.ReshareProgram × moulin_mpc.program.Program)
  := do
  let (sum_masks, program1) ← placement.Placement.sum_masks placement1 program
  let (mt, program2) ← placement.Placement.mac_masks placement1 program1
  let sets ← placement.Placement.rows placement1
  let i := alloc.vec.Vec.len sets
  let i1 ← i - 1#usize
  let loading ← load.Loading.new placement.RESHARED_KEY i1 mt
  ok ({ round := 0#usize, sets, loading, sum_masks }, program2)

/-- [moulin_unaided::reshare::program::{moulin_unaided::reshare::program::ReshareProgram}::dealt]:
    Source: 'moulin/unaided/src/reshare/program.rs' -/
def _root_.moulin_unaided.reshare.program.ReshareProgram.dealt
  (self : reshare.program.ReshareProgram)
  (program : moulin_mpc.program.Program) :
  Result (moulin_mpc.program.Wires × moulin_mpc.program.Program)
  := do
  let s := alloc.vec.Vec.deref self.sets
  load.Loading.masks self.loading program s

/-- [moulin_unaided::reshare::program::{moulin_unaided::reshare::program::ReshareProgram}::stage]:
    Source: 'moulin/unaided/src/reshare/program.rs' -/
def _root_.moulin_unaided.reshare.program.ReshareProgram.stage
  (self : reshare.program.ReshareProgram)
  (program : moulin_mpc.program.Program) (toss : moulin_mpc.toss.Coin) :
  Result ((core.result.Result Bool moulin_mpc.error.Abort) ×
    reshare.program.ReshareProgram × moulin_mpc.program.Program)
  := do
  let i ← self.round + 1#usize
  match i.val with
  | 1 =>
    let (dealt, program1) ←
      reshare.program.ReshareProgram.dealt { self with round := 1#usize }
        program
    let (r, program2) ←
      keygen.program.open_dealing_sums program1 toss dealt self.sum_masks
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ =>
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
      let (program3, s1) ← moulin_mpc.mac.link_keys program2 s
      let v := deref_mut_back s1
      let (p, index_mut_back) ←
        alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice
          moulin_mpc.mac.Placed) v placement.CONVERSION
      let (program4, p1) ← convert.carry program3 p dealt
      let v1 := index_mut_back p1
      let (s2, deref_mut_back1) ← lift (alloc.vec.Vec.deref_mut v1)
      let (program5, s3) ← load.Loading.first self.loading program4 s2
      let v2 := deref_mut_back1 s3
      ok (core.result.Result.Ok true,
        { self with round := 1#usize, sets := v2 }, program5)
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ←
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          Bool (core.convert.FromSame moulin_mpc.error.Abort) residual
      ok (r1, { self with round := 1#usize }, program2)
  | 2 =>
    let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self.sets)
    let (program1, s1) ← load.Loading.second self.loading program s
    let v := deref_mut_back s1
    ok (core.result.Result.Ok true, { self with round := 2#usize, sets := v },
      program1)
  | _ => ok (core.result.Result.Ok false, { self with round := i }, program)

/-- [moulin_unaided::reshare::program::{moulin_unaided::reshare::program::ReshareProgram}::keep]:
    Source: 'moulin/unaided/src/reshare/program.rs' -/
def _root_.moulin_unaided.reshare.program.ReshareProgram.keep
  (self : reshare.program.ReshareProgram)
  (program : moulin_mpc.program.Program) :
  Result reshare.program.Kept
  := do
  let s := alloc.vec.Vec.deref self.sets
  let loaded ← load.Loading.keep self.loading program s
  let p ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.CONVERSION
  let r ← moulin_mpc.mac.Placed.keep p program
  let p1 ←
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
      moulin_mpc.mac.Placed) self.sets placement.SEED
  let r1 ← moulin_mpc.mac.Placed.keep p1 program
  ok { conversion := r, seed := r1, loaded }

end moulin_unaided
