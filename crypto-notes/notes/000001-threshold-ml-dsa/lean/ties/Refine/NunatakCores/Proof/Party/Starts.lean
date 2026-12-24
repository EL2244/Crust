import Refine.NunatakCores.Proof.Party.Rounds
import Refine.NunatakCores.Proof.Sign.Digests
import Refine.NunatakCores.Proof.Keys.Write
import Refine.NunatakCores.Proof.View.Limits
import Refine.NunatakCores.Proof.Profile.Rows
import Refine.Mldsa.Proof.Hash
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)
variable [X : nunatak_cores.Ext]

theorem starts_holds : Starts := by
  refine fun W => ⟨fun g ctx M => ?_, fun share keys hs hk => ?_, fun P sets => ?_⟩
  · unfold Approval.new
    refine spec_bind (Mldsa.mu_spec g.tr ctx M) ?_
    rintro (_ | mu) ⟨h1, h2⟩
    · simpa using h1
    simp only [branch_some, lift, bind_tc_ok]
    refine spec_bind (digest_spec _ _ (by constructor <;> decide +kernel)) fun d hd => (spec_ok _).2 ⟨by simpa using h1, ?_⟩
    rintro _ ⟨⟩
    refine ⟨rfl, rfl, ?_, h2 mu rfl⟩
    rw [hd, ← show (Slice.len ctx).val = ctx.val.length by simp, ← Proof.low_byte']
    simp [joined, Rust.parts, le]
    rfl
  · unfold Party.new
    refine spec_bind (Proof.validRow_spec W _) fun b hb => ?_
    rw [if_pos (hb.2 hs.group.row)]
    refine spec_bind (Proof.share_fits_spec W share keys hs hk) fun b1 hb1 => ?_
    split
    · refine spec_bind (Proof.limits_spec W _ hs.group.row hs.group.t) fun L hL => ?_
      refine spec_bind (Proof.group_encode_spec W _ hs.group) fun v hv => ?_
      refine spec_bind (Proof.layer_spec keys _ hk) fun v1 hv1 => ?_
      simp only [zeroize.Zeroizing.new, pool.Pool.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok]
      refine (spec_ok _).2 ⟨⟨hs, ⟨hk, hb1.1 ‹_›⟩, by rw [← hv, ← deref_val v]; exact hv1, hL, FitMemory.empty _ _, fun _ e => by cases e⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact (spec_ok _).2 ⟨rfl, fun c => ‹¬ _› (hb1.2 c)⟩
  · unfold Party.admit_sets
    step as ⟨v, hv⟩
    rw [hv]; rfl

end Refine.NunatakCores
