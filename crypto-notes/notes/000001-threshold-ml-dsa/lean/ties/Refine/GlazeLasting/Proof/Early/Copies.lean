import Refine.GlazeLasting.Proof.Use.Held
import Refine.GlazeLasting.Proof.Use.Group
import Refine.GlazeJoined.Proof.Sign.Respond
import Refine.GlazeJoined.Proof.Rows
import Refine.GlazeJoined.Proof.Rotation
import Refine.GlazeJoined.Proof.Nonce
import Refine.GlazeJoined.Proof.Verify
import Refine.GlazeJoined.Proof.Prove
/-! # The functions that are copies of those of glaze-joined -/
noncomputable section
namespace Refine.GlazeLasting.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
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

variable [Ext] {g : keys.Group} {A Φ} {K : keys.Key}
/-- The key, read in the plain form. -/
def plainKey (K : keys.Key) : keys.Key := { K with form := ⟨1#u8, 192#u8⟩ }
/-- The group is built, and the key serves it and meets GlazeJoined.Tested. -/
structure Env (g : keys.Group) (A : Glaze.Dealer.Matrix g.public.format) (Φ : Glaze.Steering.File) (K : keys.Key) : Prop where
  (w64 : Words64) (built : Built g A Φ) (serves : (keyOf g A K).Serves (setting g A Φ)) (tested : Tested g.row K)
theorem Env.plain (E : Env g A Φ K) : GlazeJoined.Sign.Env (plainOf g) A Φ (plainKey K) :=
  ⟨E.w64, E.built.plain, ⟨E.serves.1, rfl, E.serves.2.2⟩, ⟨E.tested.set, E.tested.share, E.tested.kappa, E.tested.rest, E.tested.variances, E.tested.range⟩,
    GlazeJoined.rotates, GlazeJoined.nonces, GlazeJoined.rowsHold, GlazeJoined.verifies, GlazeJoined.proves, GlazeJoined.lengths⟩

theorem add_mask_eq : sign.add_mask = glaze_joined.sign.add_mask := by
  funext v pair label up
  unfold sign.add_mask glaze_joined.sign.add_mask sign.add_mask_loop0 glaze_joined.sign.add_mask_loop0
  rfl
theorem response_eq (label c y) : sign.response g K label c y = glaze_joined.sign.respond (plainOf g) (plainKey K) label c y := by
  have a (it z) : sign.response_loop0 it K label z = glaze_joined.sign.respond_loop0 it (plainKey K) label z := by
    unfold sign.response_loop0 glaze_joined.sign.respond_loop0 sign.response_loop0.body glaze_joined.sign.respond_loop0.body
    simp only [kd, bind_tc_ok, add_mask_eq]; rfl
  have b (it z i v) : sign.response_loop1 it K c y z i v = glaze_joined.sign.respond_loop1 it (plainKey K) c y z i v := by
    unfold sign.response_loop1 glaze_joined.sign.respond_loop1 sign.response_loop1.body glaze_joined.sign.respond_loop1.body
      sign.response_loop1_loop0 glaze_joined.sign.respond_loop1_loop0
    simp only [kd, bind_tc_ok]; rfl
  unfold sign.response glaze_joined.sign.respond glaze_joined.wire.response_bytes
  simp only [kd, gd, bind_tc_ok, a, b]; rfl
theorem response_spec (E : Env g A Φ K) (label : Digest) (c : Glaze.Ints) (hc : Small 1 (ip c)) (y : Slice Glaze.Ints)
    (hy : y.val.length = (setting g A Φ).l ∧ ∀ v ∈ y.val, Small 45 (ip v)) : sign.response g K label c y ⦃ r =>
      text r = GlazeJoined.Pool.respond cshake (setting g A Φ) (keyOf g A K) (bytes label.val) (ip c) (y.val.map ip) ⦄ :=
  response_eq label c y ▸ GlazeJoined.Sign.respond_spec E.plain label c hc y hy
theorem sent_score_eq (c x e d) : sign.sent_score g K c x e d = glaze_joined.sign.sent_score (plainOf g) (plainKey K) c x e d := by
  unfold sign.sent_score glaze_joined.sign.sent_score glaze_joined.sign.widened
  simp only [kd, gd, bind_tc_ok, bind_assoc]
  rfl
theorem pads_eq : sign.steps.Pool.commit_loop1 = glaze_joined.sign.Pool.commit_loop1 := by
  funext it i c s cells out n m
  unfold sign.steps.Pool.commit_loop1 glaze_joined.sign.Pool.commit_loop1
  rfl

end Refine.GlazeLasting.Sign
