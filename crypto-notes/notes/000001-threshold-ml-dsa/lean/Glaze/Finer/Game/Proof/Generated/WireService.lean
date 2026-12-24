import Glaze.Finer.Game.Proof.Generated.WireServiceCount
import Glaze.Finer.Game.Proof.Generated.WireServiceProvides
-- A copy of `Glaze.Game.Proof.Generated.WireService` for cells of 11 bits and more signers.
/-! # The service of signatures and encapsulations: the three claims -/
namespace Glaze.Game.Generated

theorem provides : Provides := WireService.provides
theorem served_eq : Served := WireService.served_of WireService.client_once
theorem clientCalls : ClientCalls := WireService.clientCalls

end Glaze.Game.Generated
