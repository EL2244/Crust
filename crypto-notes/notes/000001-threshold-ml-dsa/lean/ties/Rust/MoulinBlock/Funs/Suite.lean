-- Written by code/translate.sh from the crate moulin-block. Do not edit.
import Aeneas
import Rust.Std.Funs
import Rust.MoulinBlock.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

namespace moulin_block

variable [X : moulin_unaided.Ext]

/-- [moulin_block::suite::NOISE]
    Source: 'moulin/block/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.suite.NOISE : Result (Array Std.U64 13#usize) := do
  let s ← moulin_lines.suite.SUITE_18
  ok s.thresholds

/-- [moulin_block::suite::LARGE]
    Source: 'moulin/block/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.suite.LARGE : Result moulin_core.params.Params := do
  let p ← moulin_core.params.FIPS_LARGE
  ok
    {
      p
        with
        id := 6#u32,
        window :=
          (Array.make 2#usize [ 1616696263796#u64, 10192341052131#u64 ])
    }

/-- [moulin_block::suite::SMALL]
    Source: 'moulin/block/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.suite.SMALL : Result moulin_core.params.Params := do
  let p ← moulin_core.params.FIPS_SMALL
  ok
    {
      p
        with
        id := 5#u32,
        window :=
          (Array.make 2#usize [ 1348691429588#u64, 10692616742653#u64 ])
    }

/-- [moulin_block::suite::params]:
    Source: 'moulin/block/src/suite.rs' -/
def _root_.moulin_block.suite.params
  (set : Std.U8) (signers : Std.Usize) :
  Result (Option moulin_core.params.Params)
  := do
  if set = moulin_unaided.committee.BLOCKS
  then
    let p ← suite.SMALL
    let i ← lift (UScalar.cast .Usize p.signers)
    if signers <= i
    then let p1 ← suite.SMALL
         ok (some p1)
    else
      if set = moulin_unaided.committee.WIDE_BLOCKS
      then
        let p1 ← suite.LARGE
        let i1 ← lift (UScalar.cast .Usize p1.signers)
        if signers <= i1
        then let p2 ← suite.LARGE
             ok (some p2)
        else ok none
      else ok none
  else
    if set = moulin_unaided.committee.WIDE_BLOCKS
    then
      let p ← suite.LARGE
      let i ← lift (UScalar.cast .Usize p.signers)
      if signers <= i
      then let p1 ← suite.LARGE
           ok (some p1)
      else ok none
    else ok none

/-- [moulin_block::suite::serving]:
    Source: 'moulin/block/src/suite.rs' -/
def _root_.moulin_block.suite.serving
  (committee : moulin_unaided.committee.Committee)
  (key : moulin_unaided.share.GroupKey) (signers : Slice Std.U8) :
  Result (core.result.Result moulin_core.params.Params moulin_mpc.error.Abort)
  := do
  let a ← moulin_unaided.committee.Committee.hash committee
  let b ←
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 key.committee a
  let b1 : Bool ←
    if b
    then moulin_unaided.committee.Committee.is_quorum committee signers
    else ok false
  let r ← moulin_mpc.error.check moulin_mpc.error.Abort.Task b1
  let cf ← core.result.Result.Insts.CoreOpsTry.branch r
  match cf with
  | core.ops.control_flow.ControlFlow.Continue _ =>
    let i ← moulin_unaided.committee.Committee.set committee
    let i1 := Slice.len signers
    let o ← suite.params i i1
    match o with
    | none => ok (core.result.Result.Err moulin_mpc.error.Abort.Task)
    | some params => ok (core.result.Result.Ok params)
  | core.ops.control_flow.ControlFlow.Break residual =>
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
      moulin_core.params.Params (core.convert.FromSame moulin_mpc.error.Abort)
      residual

/-- Trait implementation: [moulin_block::suite::{impl moulin_block::suite::sealed::Sealed for moulin_block::suite::Eighteen}]
    Source: 'moulin/block/src/suite.rs' -/
@[reducible]
def _root_.moulin_block.suite.Eighteen.Insts.Moulin_blockSuiteSealedSealed : suite.sealed.Sealed
  suite.Eighteen := {
}

/-- [moulin_block::suite::{impl moulin_block::suite::Suite for moulin_block::suite::Eighteen}::STACKS]
    Source: 'moulin/block/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.suite.Eighteen.Insts.Moulin_blockSuiteSuite.STACKS : Std.Usize := 6#usize

/-- [moulin_block::suite::{impl moulin_block::suite::Suite for moulin_block::suite::Eighteen}::PROFILE]
    Source: 'moulin/block/src/suite.rs' -/
@[global_simps, irreducible]
def _root_.moulin_block.suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE
  : moulin_lines.profile.Profile :=
  moulin_lines.profile.D18

/-- Trait implementation: [moulin_block::suite::{impl moulin_block::suite::Suite for moulin_block::suite::Eighteen}]
    Source: 'moulin/block/src/suite.rs' -/
@[reducible]
def _root_.moulin_block.suite.Eighteen.Insts.Moulin_blockSuiteSuite : suite.Suite suite.Eighteen
  := {
  PROFILE := ok suite.Eighteen.Insts.Moulin_blockSuiteSuite.PROFILE
  STACKS := ok suite.Eighteen.Insts.Moulin_blockSuiteSuite.STACKS
  sealedSealedInst := suite.Eighteen.Insts.Moulin_blockSuiteSealedSealed
}

end moulin_block
