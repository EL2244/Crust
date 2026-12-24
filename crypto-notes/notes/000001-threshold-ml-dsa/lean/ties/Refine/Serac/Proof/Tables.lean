import Refine.Serac.Proof.Tables.Kit
/-! # The calls on tables run the scripts -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Classical Scripts

theorem runsTables_holds : RunsTables := fun W _ _ _ S _ _ cp =>
  ⟨fun bits _ h => products_runs W _ bits h,
    fun cells all more a b c => ⟨fun _ => below_runs W S cp cells all more a b c, fun _ _ => choice_runs W S cp cells all more a b c⟩,
    fun k fair _ a b => coin_runs W S cp k fair a b,
    fun e β E _ h => spec_mono (cells_runs W S e β E h) fun _ h => ⟨h.1, h.2.1⟩⟩

end Refine.Serac.Proof
