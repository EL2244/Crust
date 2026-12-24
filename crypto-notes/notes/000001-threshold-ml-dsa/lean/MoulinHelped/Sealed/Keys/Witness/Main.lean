import MoulinHelped.Sealed.Keys.Witness.Signs
import MoulinHelped.Sealed.Keys.Witness.Controls
import MoulinHelped.Sealed.Keys.Witness.Hands
/-! # The witnesses and controls for key runs of helped Moulin under the sealed layer -/
namespace MoulinHelped.Sealed.Keys.Witness.Main
theorem roomy : Roomy := Keys.roomy
theorem decodes : Decodes := Keys.decodes
theorem stores : Stores := Seen.stores_signs.1
theorem signs : Signs := Seen.stores_signs.2
theorem hands : Hands := Keys.hands
theorem changed : Changed := Keys.changed
end MoulinHelped.Sealed.Keys.Witness.Main
