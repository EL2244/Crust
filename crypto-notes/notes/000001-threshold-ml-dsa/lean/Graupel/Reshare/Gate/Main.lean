import Graupel.Reshare.Gate.Proof.Game
/-! # The top theorems on the gate of a resharing -/
namespace Graupel.Reshare
theorem new_party_waits : Gate.Waits := Gate.waits
theorem new_party_waits_from_cca : Gate.WaitsFromCca := Gate.waitsFromCca
theorem gate_costs : Gate.Costs := Gate.costs
end Graupel.Reshare
