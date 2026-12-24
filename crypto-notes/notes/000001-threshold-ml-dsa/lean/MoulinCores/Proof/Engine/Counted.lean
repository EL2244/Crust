import MoulinCores.Proof.Engine.Counted.Make
import MoulinCores.Proof.Engine.Counted.Carry
import MoulinCores.Proof.Engine.Counted.NonceKit

/-! # Counted circuits meet the premises -/
namespace MoulinCores.Run

theorem circuitsCounted : CircuitsCounted := ⟨nonceCircuit_small, fun _ => kitCircuit_small, coreCircuit_small carryCircuit⟩

end MoulinCores.Run
