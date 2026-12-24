import Refine.SeedEngineFirm.Proof.Sweep.Whole
import Refine.SeedEngineFirm.Proof.Sweep.Take
/-! # The claims of Statement.Sweep -/
namespace Refine.SeedEngineFirm.Proof

theorem unitTables_holds : UnitTables := Pass.unitTables
theorem rowSizes_holds : RowSizes := Pass.rowSizes
theorem sweeps_holds : Sweeps := Pass.sweeps
theorem takesRows_holds : TakesRows := Pass.takesRows
theorem packs_holds : Packs := Pass.packs

end Refine.SeedEngineFirm.Proof
