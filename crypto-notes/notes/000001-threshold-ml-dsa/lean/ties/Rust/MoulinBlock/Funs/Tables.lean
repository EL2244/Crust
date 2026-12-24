-- Written by code/translate.sh from the crate moulin-block. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinBlock.Types
import Rust.MoulinBlock.Funs.Maps
import Rust.MoulinBlock.Funs.Placement
import Rust.MoulinBlock.Funs.Suite
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_block

variable [X : moulin_unaided.Ext]

/-- [moulin_block::tables::{moulin_block::tables::Tables<S>}::new]:
    Source: 'moulin/block/src/tables.rs' -/
def _root_.moulin_block.tables.Tables.new
  {S : Type} (suiteSuiteInst : suite.Suite S) (crs : moulin_mpc.crs.Crs) :
  Result (tables.Tables S)
  := do
  let p ← suiteSuiteInst.PROFILE
  let i ← suiteSuiteInst.STACKS
  let placement1 ← placement.Placement.new p i
  let p1 ← suiteSuiteInst.PROFILE
  let m ← maps.Mixer.new p1
  let mixer ← alloc.sync.Arc.new m
  ok { crs, placement := placement1, mixer, suite := () }

/-- [moulin_block::tables::{moulin_block::tables::Tables<S>}::prepare]:
    Source: 'moulin/block/src/tables.rs' -/
def _root_.moulin_block.tables.Tables.prepare
  {S : Type} (suiteSuiteInst : suite.Suite S) (self : tables.Tables S)
  (committee : moulin_unaided.committee.Committee)
  (key : moulin_unaided.share.GroupKey) (signers : Slice Std.U8) :
  Result ((core.result.Result Unit moulin_mpc.error.Abort) × (tables.Tables S))
  := do
  let r ← suite.serving committee key signers
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let a ← moulin_unaided.share.GroupKey.impl.crs_seed key
    let l ← placement.Placement.impl.layout self.placement
    let c ← moulin_mpc.crs.Crs.expand_for self.crs (some a) signers l
    ok (core.result.Result.Ok (), { self with crs := c })
  | core.ops.control_flow.ControlFlow.Break residual =>
    let r1 ←
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
        Unit (core.convert.FromSame moulin_mpc.error.Abort) residual
    ok (r1, self)

/-- [moulin_block::tables::{moulin_block::tables::Tables<S>}::crs]:
    Source: 'moulin/block/src/tables.rs' -/
def _root_.moulin_block.tables.Tables.impl.crs
  {S : Type} (suiteSuiteInst : suite.Suite S) (self : tables.Tables S) :
  Result (moulin_mpc.crs.Crs × (moulin_mpc.crs.Crs → tables.Tables S))
  := do
  let back := fun c => { self with crs := c }
  ok (self.crs, back)

end moulin_block
