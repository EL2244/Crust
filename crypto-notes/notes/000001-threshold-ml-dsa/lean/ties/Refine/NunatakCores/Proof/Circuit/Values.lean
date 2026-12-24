import Refine.NunatakCores.Proof.Circuit.Values.Lines
/-! # The scripts add -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
open Values

theorem adding : Adding := fun _ _ _ _ _ _ _ L _ _ g =>
  ⟨fun _ _ h e => let ⟨a, b, d⟩ := add_ok L e g; ⟨a, b, d h⟩, fun _ _ _ _ _ ha hn hw hm e => lines_ok L ha hn hw hm e g,
    fun _ _ _ _ hp e => carry_ok L hp e g⟩

end Refine.NunatakCores.Proof
