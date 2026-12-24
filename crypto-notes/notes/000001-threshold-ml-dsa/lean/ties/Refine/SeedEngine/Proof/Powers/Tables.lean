import Refine.SeedEngine.Proof.Powers.Tables.Apply
/-! # Tables of powers -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

theorem tables_holds : Tables := fun W =>
  ⟨fun bases bits numbers => PowerTables.newTables_spec W bases bits numbers, fun _ _ _ t e out => PowerTables.apply_spec W t e out⟩

end Refine.SeedEngine.Proof
