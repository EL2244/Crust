import Ml87.Glaze.Centred.Proof.Service.Calls
import Ml87.Glaze.Centred.Proof.Service.Provides
-- A copy of `Glaze.Centred.Proof.Service.Main` at the constants of ML-DSA-87.
/-! # The service of signatures and encapsulations: the four claims -/
namespace Glaze.Game.Generated

theorem served_eq : Served := Serves.served_of Serves.client_once
theorem provides : Provides := Serves.provides
theorem solverCalls : SolverCalls := Serves.solverCalls
theorem allNames : AllNames := Serves.allNames

end Glaze.Game.Generated
