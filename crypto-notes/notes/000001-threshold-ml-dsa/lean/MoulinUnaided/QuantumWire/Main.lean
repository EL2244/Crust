import MoulinUnaided.Witness.QuantumWireWins
import MoulinUnaided.Main
import Common.Channels.Quantum.Main
/-! # The theorems on unaided Moulin on real messages, against quantum adversaries -/
namespace MoulinUnaided.QuantumWire.Main

theorem on_wire : OnWire := (composes_of online Common.Channels.Quantum.Main.realizes).1
theorem secure : Secure := (composes_of online Common.Channels.Quantum.Main.realizes).2.1
theorem at_stock : AtStock := (composes_of online Common.Channels.Quantum.Main.realizes).2.2.1
theorem in_numbers : Figure := (composes_of online Common.Channels.Quantum.Main.realizes).2.2.2
theorem solvers : Solvers := QuantumWire.solvers
theorem added_terms : Small := small
theorem probes : Witness.Probes := Witness.probes
theorem covers : Covers := QuantumWire.covers
theorem played : Played := QuantumWire.played
theorem wide : Wide := QuantumWire.wide
theorem deep : Deep := deep_of online Common.Channels.Quantum.Main.deep
theorem wins : Controls.Wire.WinsInside := Controls.Wire.winsInside
end MoulinUnaided.QuantumWire.Main
