import MoulinCores.Proof.Late.Link
import MoulinCores.Proof.Late.Swap
import MoulinCores.Proof.Late.Blind

/-! # Hop 7, with the late draws of hops 3 and 6 -/
namespace MoulinCores

theorem stepLate : StepLate := Late.joined Late.links Late.swaps Late.blinds

end MoulinCores
