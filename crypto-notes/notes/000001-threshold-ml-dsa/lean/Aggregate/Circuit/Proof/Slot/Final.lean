import Aggregate.Circuit.Proof.Slot.All
import Aggregate.Circuit.Proof.Slot.Count
import Aggregate.Circuit.Proof.Slot.DecodeOk

namespace Aggregate.Circuit.Rounds.Circ.Slot

theorem decodeOk : DecodeOk := fun z c h hp n => decode_ok z c h hp n

theorem countOk : CountOk := fun z h => count_ok z h

theorem slot_sound : SlotSound := slot_sound_of decodeOk countOk

end Aggregate.Circuit.Rounds.Circ.Slot
