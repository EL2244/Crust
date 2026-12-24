import Refine.GlazeLevers.Proof.Signer.Rounds
/-! # The calls of a signer compute their steps -/
noncomputable section
namespace Refine.GlazeLevers.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store check_eq
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open GlazeLasting.Sign (Premises Seed orElse lift_ok lift_error ok_bind error_bind check_eq on_check on_outcome test_ok)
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
open glaze_lasting.error (Abort)

/-- A result is read as a step. -/
theorem read_ok [Ext] {α : Type} {f : α → Option sign.Step} {g A Φ K} {r : core.result.Result α Abort} {s L y} (q : Told f g A Φ K r s L y) :
    Alike OutIs (asStep f r) y.1 ∧ SignerIs g A Φ K s y.2.1 ∧ IsLoaded L y.2.2 ∧ y.2.1.On (keyOf g A K) y.2.2 := by
  refine ⟨?_, q.2⟩
  have := q.1
  generalize y.1 = z at this ⊢
  cases r <;> cases z <;> exact this

theorem claim : Claim := by
  intro _ S C O _ _ _ _ _ _ _ w64 g A Φ K h Γ κ
  refine ⟨(spec_ok _).2 ⟨rfl, rfl, .none, rfl⟩, fun s σ I => ⟨congrArg ok I.key, congrArg ok I.key, fun L l hL on a ha => ?_⟩⟩
  cases a <;> simp only [Ask.run, Ask.call', Signer.step]
  case «end» => simp only [sign.Signer.end, bind_tc_ok]; exact Glaze.Runs.ok ⟨trivial, I.ended, hL, on_ended⟩
  · exact GlazeJoined.Sign.Runs.then _ (start_call (S := S) (C := C) (O := O) h I hL on ha.1 ha.2.1 _ _ _) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (round_call h I hL on _ ha) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (resume_call h I hL on w64) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (retire_call (S := S) (C := C) (O := O) I hL on _) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (commit_call h I hL on _ ha _) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (reveal_call h I hL on _ ha.1 _ ha.2) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (score_call h I hL on _ ha _) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (prove_call h I hL on _ ha _) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (weigh_call I hL on _ ha) fun _ _ q => (spec_ok _).2 (read_ok q)
  · exact GlazeJoined.Sign.Runs.then _ (answer_call h I hL on _ ha) fun _ _ q => (spec_ok _).2 (read_ok q)

end Refine.GlazeLevers.Sign
