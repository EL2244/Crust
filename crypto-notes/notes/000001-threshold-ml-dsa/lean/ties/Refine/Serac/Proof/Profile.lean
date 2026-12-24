import Refine.Serac.Proof.Profile.Calls
/-! # The claims on profiles -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)


theorem rows_holds : Rows := fun W => ⟨valid_spec W, row_spec W, fun _ => rfl, fun _ _ => profileBytes_inj,
  fun p h => ⟨encodeRow_spec h, fits_spec p, dealing_spec W h, chain_table h⟩⟩
theorem crews_holds : Crews := fun W _ h S => ⟨fun P τ => roles_spec W S P τ h, parts_spec W S h⟩

end Refine.Serac.Proof
