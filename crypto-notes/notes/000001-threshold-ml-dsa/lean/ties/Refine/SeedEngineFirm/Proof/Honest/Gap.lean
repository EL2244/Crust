import Refine.SeedEngineFirm.Proof.Honest.Gap.Passes
/-! # The claims of Statement.HonestGap -/
namespace Refine.SeedEngineFirm.Proof
open Honest
theorem wiresShared : WiresShared := Gap.wires_shared
theorem linkHolds : LinkHolds := Gap.link_holds
theorem batchPasses : Honest.BatchPasses := Gap.batch_passes
end Refine.SeedEngineFirm.Proof
