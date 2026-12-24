import Graupel.Turns.Keys.Strong.Proof.Zero.Costs
import Graupel.Turns.Keys.Strong.Proof.Zero.Counts
import Graupel.Turns.Keys.Strong.Proof.Zero.Crossing
import Graupel.Turns.Keys.Strong.Proof.Zero.Follow
import Graupel.Turns.Keys.Strong.Proof.Zero.Parts
import Graupel.Turns.Keys.Strong.Proof.Zero.Random
import Graupel.Turns.Keys.Strong.Proof.Zero.Relays
/-! # After key generation, the strong forms of form 0 by turns: the claims from their hops -/
namespace Graupel.Turns.Keys.Strong.Zero
theorem fromGraupel : FromGraupel := fromGraupel_of random_functions crossing follows keyed_le counted
theorem unforgeable_of : Plain.Unforgeable → Unforgeable := unforgeable_of_parts fromGraupel counts relays
end Graupel.Turns.Keys.Strong.Zero
