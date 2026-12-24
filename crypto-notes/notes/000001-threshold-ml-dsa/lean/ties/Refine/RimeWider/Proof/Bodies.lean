import Refine.RimeWider.Proof.Bodies.Session
import Refine.RimeWider.Proof.Bodies.Keys
import Refine.RimeWider.Proof.Bodies.Sets
import Refine.RimeWider.Proof.Bodies.Signs
import Refine.AllLive.Proof.Bodies
/-! # The bodies of the hashes meet their laws -/
noncomputable section
namespace Refine.RimeWider
open Body

theorem Proof.bodies : Bodies := by
  intro X φ h e
  have holders (ρ : Row) : ρ.holders φ.standard = ρ.holders φ := by unfold Row.holders; rw [e]; rfl
  have groups (ρ : Row) : ρ.groups φ.standard = ρ.groups φ := by unfold Row.groups; rw [e]; rfl
  have : all_live_hash.Ext := { X.toAllLive.toExt with }
  refine @Computes.mk (RimeWider.bodies X) φ.standard AllLive.Tie.Body.h_body h_body matrix_body
    (fun head n g m h1 h2 _ full => sets_body head n g m h1 h2 full) ?_ identity_body (fun k c m r _ => sign_body k c m r)
    verify_body h.ek h.valid h.enc h.dec row_body head_body group_body piece_body groupKey_body noise_body ownKey_body token_body
    nonce_body seed_body commit_body commitPad_body session_body label_body pad_body coins_body mask_body subSeed_body
    subSeed64_body description_body run_body draw_body entry_body view_body coin_body pair_body sealing_body seedDigest_body
    salt_body keygenMask_body contribution_body opening_body kid_body enrolments_body dealKey_body deal_body seedsTag_body
    parcelPad_body parcel_body recordTag_body drawOn_body contributionPad_body
  intro x ρ i count held sets fixed h1 h2 h3 h4
  simp only [Row.held, Row.own, holders, groups]
  exact h.weights x ρ i count held sets fixed h1 h2 h3 h4
end Refine.RimeWider
