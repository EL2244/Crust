import MoulinUnaided.Proof.Joined.QuantumWireSolvers
import MoulinUnaided.Joined.Main
import MoulinUnaided.Witness.JoinedWire
import Common.Channels.Quantum.Main
/-! # The theorems on unaided Moulin on the lattice engine and on real messages, against quantum adversaries -/
namespace MoulinUnaided.Joined.QuantumWire.Main

theorem on_wire : OnWire := onWire_of Common.Channels.Quantum.Main.realizes joined_on_board
theorem secure : Secure := secure_of joined_to_signer on_wire
theorem at_stock : AtStock := atStock_of joined_to_signer on_wire
theorem in_numbers : Figure := figure_of joined_to_signer on_wire
theorem solvers : Solvers := QuantumWire.solvers
theorem covers : Covers := QuantumWire.covers
theorem played : Played := QuantumWire.played
theorem wide : Wide := QuantumWire.wide
theorem delivers : WirePath.Delivers := WirePath.delivers
theorem needed : WirePath.Needed := WirePath.needed
theorem forges : WirePath.Forges := WirePath.forges
theorem wins : WirePath.Wins := WirePath.wins
end MoulinUnaided.Joined.QuantumWire.Main
