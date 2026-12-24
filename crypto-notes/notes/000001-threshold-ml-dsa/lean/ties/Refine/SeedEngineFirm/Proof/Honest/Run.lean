import Refine.SeedEngineFirm.Proof.Honest.Run.Passes
import Refine.SeedEngineFirm.Proof.Honest.Run.Rows
/-! # The claims of Statement.HonestRun -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem runWiresShared : RunWiresShared := Run.wires_shared
theorem runRowsHold : RunRowsHold := Run.rows_hold
theorem runPasses : RunPasses := Run.run_passes runRowsHold
end Refine.SeedEngineFirm.Proof
