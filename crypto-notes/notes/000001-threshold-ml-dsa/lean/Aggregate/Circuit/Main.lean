import Aggregate.Circuit.Proof.Slot.Final
/-! The theorem on the circuit for one signature. Its claim stands in `Aggregate.Circuit.Statement`. -/
namespace Aggregate.Circuit
theorem slot : Rounds.Circ.Slot.SlotSound :=
  Rounds.Circ.Slot.slot_sound
end Aggregate.Circuit
