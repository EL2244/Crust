import Graupel.Keygen.Program.Fixed.Main
import Graupel.Keygen.Program.Proof.QuantumWire
/-! # Graupel's key generation on the engine, against quantum adversaries: top theorems -/
namespace Graupel.Keygen.Program.Quantum.Main

theorem played : Played := Quantum.played
theorem covers : Covers := Quantum.covers
theorem lifted : Lifted := liftedClaim
theorem solvers : Solvers := Quantum.solvers
theorem first_session : Single := singles
theorem on_network : Bound := bound Program.Main.on_network
theorem wire_played : QuantumWire.Played := QuantumWire.played
theorem wire_covers : QuantumWire.Covers := QuantumWire.covers
theorem wire_lifted : QuantumWire.Lifted := QuantumWire.liftedClaim
theorem wire_solvers : QuantumWire.Solvers := QuantumWire.solvers
theorem on_wire : QuantumWire.Bound := QuantumWire.bound Fixed.Main.on_wire
end Graupel.Keygen.Program.Quantum.Main
