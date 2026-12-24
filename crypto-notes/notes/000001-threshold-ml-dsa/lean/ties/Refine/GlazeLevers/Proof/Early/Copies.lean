import Refine.GlazeLevers.Proof.Use.Held
import Refine.GlazeLasting.Proof.Early
/-! # The functions that are copies of those of glaze-lasting -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign
open Common (Bytes)
open Fips204 (R)
open Mldsa (Gives read intProduct par)
open Glaze (F Four Flow Runs Words64 Holds Canon Small Vec cshake fp fourOf ip text strs stream digest two eight setOf latentOf fixedOf ranges Named)
open glaze_proof.field (Fp)
open glaze_joined (keys.Group keys.Key)
open GlazeJoined (Setting Key Drawn Bound Scored Tested setting keyOf keyWith Digest Bytes32 Words context cut zeros packF hedge fixing turning shifts padCommit cellPad)
open GlazeJoined.Sign (rb kd gd zd zn zm branch_ok branch_err HEAD_val vec_at vec_at' vec_mut vec_mut' vec_to vec_full vec_range_mut array_to array_to_mut slice_range
  slice_from at_map zero_u8 zero_i128 array_zero each_ok u32_cast named per_eq l_eq)
attribute [local irreducible] Glaze.Runs
set_option linter.unusedSectionVars false

variable [Ext]
theorem response_eq : @sign.response = @glaze_lasting.sign.response := by with_unfolding_all rfl
theorem sent_score_eq : @sign.sent_score = @glaze_lasting.sign.sent_score := by with_unfolding_all rfl
theorem hedged_eq : @sign.hedged = @glaze_lasting.sign.hedged := by with_unfolding_all rfl
theorem pads_eq : sign.steps.Pool.commit_loop1 = glaze_joined.sign.Pool.commit_loop1 := by
  funext it i c s cells out n m
  unfold sign.steps.Pool.commit_loop1 glaze_joined.sign.Pool.commit_loop1
  rfl

end Refine.GlazeLevers.Sign
