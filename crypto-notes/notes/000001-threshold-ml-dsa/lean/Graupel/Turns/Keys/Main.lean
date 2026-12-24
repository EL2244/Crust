import Graupel.Turns.Keys.Proof.Agrees
import Graupel.Turns.Keys.Proof.Box
import Graupel.Turns.Keys.Proof.Clear
import Graupel.Turns.Keys.Proof.FormZero.Costs
import Graupel.Turns.Keys.Proof.FormZero.Counted
import Graupel.Turns.Keys.Proof.FormZero.Follow
import Graupel.Turns.Keys.Proof.FormZero.Join
import Graupel.Turns.Keys.Proof.FormZero.Keyed
import Graupel.Turns.Keys.Proof.FormZero.Masks
import Graupel.Turns.Keys.Proof.FormZero.Named
import Graupel.Turns.Keys.Proof.FormZero.Openers
import Graupel.Turns.Keys.Proof.FormZero.Placed
import Graupel.Turns.Keys.Proof.FormZero.Random
import Graupel.Turns.Keys.Proof.OnRequest
/-! # The top theorems on Graupel on request and by turns in form 0, after a tampered dealer or the ideal key generation

The statements are in Graupel/Turns/Keys/Statement. -/
namespace Graupel.Turns.Keys
theorem stages_agree : Agrees := agrees
theorem relays : OnRequest.Relays := OnRequest.relays
theorem on_request : OnRequest.Unforgeable := OnRequest.unforgeable_of counts
theorem quantum_on_request : OnRequest.QuantumUnforgeable := OnRequest.quantumUnforgeable_of counts
theorem form_zero_from_graupel : FormZero.FromGraupel := FormZero.fromGraupel_of Box.near FormZero.random_functions FormZero.by_name
  FormZero.masks FormZero.openers FormZero.placed_le FormZero.follows FormZero.keyed_le FormZero.counted
theorem form_zero_relays : FormZero.Relays := FormZero.relays
theorem form_zero : FormZero.Unforgeable := FormZero.unforgeable_of form_zero_from_graupel FormZero.counts
theorem form_zero_costs : FormZero.Costs := FormZero.costs_of FormZero.counted
end Graupel.Turns.Keys
