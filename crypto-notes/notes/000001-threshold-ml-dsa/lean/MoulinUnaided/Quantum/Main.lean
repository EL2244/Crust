import MoulinUnaided.Witness.Quantum
import MoulinUnaided.Main
/-! # The theorems on quantum adversaries over the board -/
namespace MoulinUnaided.Quantum.Main

theorem played : Played := Quantum.played
theorem covers : Covers := Quantum.covers
theorem lifted : Lifted := Quantum.lifted
theorem solvers : Solvers := Quantum.solvers
theorem composes : Composes := composes_of online
theorem added_terms : Small := small
theorem probes : Witness.Probes := Witness.probes
theorem keeps_call : Witness.KeepsCall := Witness.keepsCall
theorem needs_room : Witness.NeedsRoom := Witness.needsRoom
end MoulinUnaided.Quantum.Main
