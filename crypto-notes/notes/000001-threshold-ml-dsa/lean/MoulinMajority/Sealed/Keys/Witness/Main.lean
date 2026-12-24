import MoulinMajority.Sealed.Keys.Witness.Signs
import MoulinMajority.Sealed.Keys.Witness.Controls
import MoulinMajority.Sealed.Keys.Witness.Hands
/-! # The witnesses and controls for key runs under the sealed layer -/
namespace MoulinMajority.Sealed.Keys.Witness.Main
theorem roomy : Roomy := Keys.roomy
theorem decodes : Decodes := Keys.decodes
theorem stores : Stores := Seen.stores_signs.1
theorem signs : Signs := Seen.stores_signs.2
theorem hands : Hands := Keys.hands
theorem changed : Changed := Keys.changed
end MoulinMajority.Sealed.Keys.Witness.Main
