import Refine.NunatakCores.Proof.Profile.Chains
import Refine.NunatakCores.Proof.Profile.Roles
/-! # The claims on profiles -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof


theorem rows_holds : Rows := fun W => ⟨validRow_spec W, row_spec W, packed_spec W, approved_by_spec W, fun _ => encodeRow_spec,
  fun _ _ => profileBytes_inj, fun _ => rfl⟩
theorem numbers_holds : Numbers := fun W p h => ⟨t_spec' h, block_spec' h, preparers_spec' h, small_spec' h, fits_spec p,
  fun s => slotE_spec' s h, first_dealer_spec p, fun h => ⟨release_bits_spec W h, centre_spec h, mask_sums_spec h, fun a b => joint_bits_spec W a b h⟩⟩
theorem chains_holds : Chains := fun W _ h => ⟨chain_spec' h, fun c => matrix_spec' c h, ranges_spec' h, places_spec' W h⟩
theorem slots_holds : Slots := fun W _ h => ⟨fun n => groups_spec' W n h, fun n s => runs_spec' W n s h,
  fun _ hn => ⟨fun _ => h.spread_runs hn, h.slotOf_lt hn⟩, words_spec' W h⟩
theorem panels_holds : Panels := panel_spec'
theorem onRoles_holds : OnRoles := fun W _ h => ⟨fun S P => roles_spec S P h, fun S A => admits_spec S A h,
  fun x hx i => ⟨narrow_spec x i h hx, fun size => panel_spec W x size i h hx⟩⟩
theorem readsProfile_holds : ReadsProfile := profile_of_spec

end Refine.NunatakCores.Proof
