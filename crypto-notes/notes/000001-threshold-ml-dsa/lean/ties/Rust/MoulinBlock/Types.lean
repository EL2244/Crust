-- Written by code/translate.sh from the crate moulin-block. Do not edit.
import Aeneas
import Rust.Std.Types
import Rust.MoulinUnaided.Funs
import Rust.MoulinLines.Funs
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_block

variable [X : moulin_unaided.Ext]

/-- [core::marker::PhantomData]
    Source: 'core/src/marker.rs' -/
@[reducible]
def _root_.moulin_block.core.marker.PhantomData (T : Type) := Unit

/-- [moulin_block::block::Phase]
    Source: 'moulin/block/src/block.rs' -/
@[discriminant isize]
inductive block.Phase where
| Nonces : block.Phase
| Upload : block.Phase
| Key : block.Phase
| Products : block.Phase
| Program : block.Phase
| FinalCheck : Std.Usize → block.Phase
| Load : block.Phase
| Commit : block.Phase
| Open : block.Phase

/-- [moulin_block::maps::Mixer]
    Source: 'moulin/block/src/maps.rs' -/
structure maps.Mixer where
  paley : moulin_lines.paley.Paley
  lines : Std.Usize
  coordinates : Std.Usize

/-- [moulin_block::program::Nonces]
    Source: 'moulin/block/src/program.rs' -/
structure program.Nonces where
  sums : moulin_mpc.program.Wires
  entry_masks : Array moulin_mpc.program.Wires 2#usize
  last : moulin_mpc.gadgets.Signs
  last_masks : moulin_mpc.program.Wires
  mixer : alloc.sync.Arc maps.Mixer
  entries : moulin_mpc.program.Wires
  values : moulin_mpc.program.Wires

/-- [moulin_block::program::BlockProgram]
    Source: 'moulin/block/src/program.rs' -/
structure program.BlockProgram where
  params : moulin_core.params.Params
  round : Std.Usize
  sets : alloc.vec.Vec moulin_mpc.mac.Placed
  loading : moulin_unaided.load.Loading
  nonces : program.Nonces
  noise : alloc.vec.Vec moulin_mpc.gadgets.Noise
  chosen : alloc.vec.Vec Std.Usize
  copies : moulin_mpc.program.Wires
  met : alloc.vec.Vec Std.Usize
  copied : moulin_mpc.program.Opened
  first_copies : alloc.vec.Vec Std.Usize

/-- [moulin_block::block::Block]
    Source: 'moulin/block/src/block.rs' -/
structure block.Block (E : Type) (S : Type) where
  suite : core.marker.PhantomData S
  channel : moulin_mpc.channel.Channel
  task : moulin_mpc.task.Task
  phase : block.Phase
  params : moulin_core.params.Params
  «public» : moulin_unaided.share.GroupKey
  key_file : alloc.vec.Vec Std.U8
  coins : moulin_mpc.coins.Coins
  prep : moulin_mpc.prep.Prep E
  toss : Option moulin_mpc.toss.Coin
  stages : Option program.BlockProgram
  kept : Option moulin_unaided.batch.program.Kept
  mod_p : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)
  mod_q : moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fq)
  lifted : alloc.vec.Vec (moulin_core.secret.Secret (alloc.vec.Vec
    moulin_core.field.Fq))
  check : moulin_mpc.check.MacCheck
  prepared : Option moulin_unaided.sign.Prepared

/-- [moulin_block::placement::Placement]
    Source: 'moulin/block/src/placement.rs' -/
structure placement.Placement where
  layout : moulin_mpc.layout.Layout
  profile : moulin_lines.profile.Profile
  group : Std.Usize
  sets : alloc.vec.Vec moulin_mpc.mac.Placed
  copies : Std.Usize
  met : alloc.vec.Vec Std.U32
  copy_numbers : alloc.vec.Vec Std.U32
  twins : alloc.vec.Vec (Array Std.U32 2#usize)
  plain : alloc.vec.Vec Std.U32
  free : alloc.vec.Vec Std.U32

/-- [moulin_block::tables::Tables]
    Source: 'moulin/block/src/tables.rs' -/
structure tables.Tables (S : Type) where
  crs : moulin_mpc.crs.Crs
  placement : moulin_block.placement.Placement
  mixer : alloc.sync.Arc maps.Mixer
  suite : core.marker.PhantomData S

/-- Trait declaration: [moulin_block::suite::sealed::Sealed]
    Source: 'moulin/block/src/suite.rs' -/
structure suite.sealed.Sealed (Self : Type) where

/-- Trait declaration: [moulin_block::suite::Suite]
    Source: 'moulin/block/src/suite.rs' -/
structure suite.Suite (Self : Type) where
  PROFILE : Result moulin_lines.profile.Profile
  STACKS : Result Std.Usize
  sealedSealedInst : suite.sealed.Sealed Self

/-- [moulin_block::maps::Lines]
    Source: 'moulin/block/src/maps.rs' -/
structure maps.Lines where
  profile : moulin_lines.profile.Profile
  «public» : alloc.vec.Vec Std.U8

/-- [moulin_block::placement::Taken]
    Source: 'moulin/block/src/placement.rs' -/
@[reducible]
def _root_.moulin_block.placement.Taken := alloc.vec.Vec Bool

/-- [moulin_block::suite::Eighteen]
    Source: 'moulin/block/src/suite.rs' -/
@[reducible]
def _root_.moulin_block.suite.Eighteen := Unit

end moulin_block
