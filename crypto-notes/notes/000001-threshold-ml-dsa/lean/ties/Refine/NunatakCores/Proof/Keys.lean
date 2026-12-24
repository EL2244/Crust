import Refine.NunatakCores.Proof.Keys.Read
import Refine.NunatakCores.Proof.Keys.Sealed
/-! # The claims on groups and stored shares -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

theorem onSlots_holds : OnSlots := fun a b ha hb => ⟨fun s hs => slot_spec a b s ha hb hs, scaled_spec a b ha hb⟩
theorem groups_holds : Groups := fun W => ⟨group_new_spec, fun g h => ⟨group_encode_spec W g h, groupBytes_length h⟩,
  fun _ _ => group_inj W, group_decode_spec W⟩
theorem shares_holds : Shares := fun W => ⟨fun sh h => ⟨share_encode_spec W sh h, stored_bytes_spec W sh h⟩,
  fun _ _ _ => holds_inj W, share_decode_spec W⟩
theorem admitsKeys_holds : AdmitsKeys := fun W sh f =>
  ⟨fun o d => bind_spec W sh f o d, derive_own_spec W sh f, fun k h => ⟨share_fits_spec W sh k f h, report_spec W sh k f h⟩⟩

end Refine.NunatakCores.Proof
