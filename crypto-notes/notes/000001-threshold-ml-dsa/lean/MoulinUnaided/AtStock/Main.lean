import MoulinUnaided.AtStock.Proof
import MoulinUnaided.Requests.Plain.Main
import MoulinUnaided.JoinedQuantumWire.Deep.Main
/-! # The theorems at the stock signer -/
namespace MoulinUnaided.AtStock.Main

theorem classical : Classical := AtStock.classical Requests.Tries.Plain.Main.figure
theorem layers : Layers := AtStock.layers Joined.QuantumWire.Deep.Main.in_numbers
theorem passes : Passes := AtStock.passes
end MoulinUnaided.AtStock.Main
