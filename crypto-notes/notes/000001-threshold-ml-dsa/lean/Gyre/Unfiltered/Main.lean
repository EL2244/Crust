import Gyre.Unfiltered.Proof.StrongTopAll
import Gyre.Unfiltered.Proof.TopAll
/-! # The unfiltered circuit: the theorems -/

namespace Gyre.Unfiltered

theorem circuit_unforgeable : Unforgeable := unforgeable
theorem circuit_stronglyUnforgeable : StronglyUnforgeable := stronglyUnforgeable
theorem circuit_signs : Signs := signs (prepareLaw bitLaw slotLaw carry) keyLaw appScale scaleShort

end Gyre.Unfiltered
