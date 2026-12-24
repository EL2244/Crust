import Ml87.Glaze.Game.Proof.Generated.WireServiceCount
import Ml87.Glaze.Game.Proof.Generated.WireServiceProvides
-- A copy of `Glaze.Game.Proof.Generated.WireService` at the constants of ML-DSA-87.
/-! # The service of signatures and encapsulations: the three claims -/
namespace Glaze.Game.Generated

theorem provides : Provides := WireService.provides
theorem served_eq : Served := WireService.served_of WireService.client_once
theorem clientCalls : ClientCalls := WireService.clientCalls

end Glaze.Game.Generated
