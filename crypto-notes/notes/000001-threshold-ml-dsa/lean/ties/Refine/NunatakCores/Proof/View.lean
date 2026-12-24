import Refine.NunatakCores.Proof.View.Take
/-! # The claims on views -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.profile (Profile Form Roles)
open Refine.SeedEngine.Proof


theorem onLimits_holds : OnLimits := fun W => ⟨limits_spec W, holds_spec, fun _ _ _ h hL step =>
  ⟨reply_bytes_spec W step h hL, sent_bytes_spec W step h hL⟩⟩
theorem onViews_holds : OnViews := fun W _ _ _ h hL => ⟨fun d mu => newView_spec W d mu h hL, fun v hv step reply => take_spec W v step reply h hL hv,
  fun v hv g released => response_spec W v g released h hL hv, fun _ _ => shown_inj⟩

end Refine.NunatakCores.Proof
