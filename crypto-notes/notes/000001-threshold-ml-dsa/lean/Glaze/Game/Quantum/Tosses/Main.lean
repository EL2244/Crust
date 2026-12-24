import Glaze.Game.Quantum.Proof.Tosses.Moved
import Glaze.Game.Quantum.Proof.Tosses.Packed
import Glaze.Game.Quantum.Proof.Tosses.Chain
import Glaze.Game.Quantum.Proof.Tosses.Sizes
import Glaze.Game.Quantum.Proof.Tosses.KeysAll
import Glaze.Game.Quantum.Proof.Tosses.Secrets
import Glaze.Game.Quantum.Proof.Tosses.Seconds
import Glaze.Game.Quantum.Proof.Tosses.Prints
import Glaze.Game.Quantum.Proof.Tosses.Settled
import Glaze.Game.Quantum.Proof.Tosses.Values
import Glaze.Game.Quantum.Proof.Tosses.Strings
import Glaze.Game.Quantum.Proof.Tosses.Arrived
/-! # Tosses against calls of `G` in superposition: the theorems -/
namespace Glaze.Game.Quantum
open Tossing
theorem tossesMoved : Moved := moved
theorem tossesSteady : Steady := steady
theorem tossesBundled : Bundled := bundled
theorem tossesNearby : Nearby := nearby_of (secrets_of keysAll) seconds prints settled packed (values_of keysAll) strings arrived
theorem tossesSized : TossSizes := tossSizes
end Glaze.Game.Quantum
