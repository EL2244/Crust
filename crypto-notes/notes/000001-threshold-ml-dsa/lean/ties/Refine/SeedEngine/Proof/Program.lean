import Refine.SeedEngine.Proof.Program.Calls
import Refine.SeedEngine.Proof.Program.Finish
import Refine.SeedEngine.Proof.Program.Closed
import Refine.SeedEngine.Proof.Program.Apart
import Refine.SeedEngine.Proof.Program.Guards
/-! # The builder: the claims -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

theorem calls_holds : Calls := Code.calls_holds
theorem grows_holds : Grows := fun _ _ h => h.extends
theorem closes_holds : Closes := fun W _ _ h => ⟨Code.finish_eq W h, fun _ hP => finish_ok h hP⟩

end Refine.SeedEngine.Batch.Build
