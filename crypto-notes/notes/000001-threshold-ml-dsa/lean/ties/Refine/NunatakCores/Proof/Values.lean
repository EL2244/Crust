import Refine.NunatakCores.Proof.Profile.Chains
import Refine.NunatakCores.Proof.Values.Places
import Refine.NunatakCores.Proof.Values.Lanes
import Refine.NunatakCores.Proof.Values.Bits
import Refine.NunatakCores.Proof.Values.Grid
/-! # The claims on values -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof


theorem places_holds : Places := fun W runs h => ⟨count_spec W runs h, fun _ _ copy hc all part n hn ha hw =>
  ⟨gather_spec W copy hc all n runs h hn ha hw, scatter_spec W copy hc all n runs part h hn ha hw⟩⟩
theorem lanes_holds : Lanes := fun W runs part all i j m a b hm hp ha h1 h2 hi hj =>
  ⟨gather_bits_spec W a b part i all j m runs hm hp ha h1 h2 hi hj, scatter_bits_spec W a b all j part i m runs hm hp ha h1 h2 hi hj⟩
theorem bits_holds : Bits := fun W => ⟨planes_spec W, add_plane_spec W, preimage_spec', weight_spec, grid_spec⟩

end Refine.NunatakCores.Proof
