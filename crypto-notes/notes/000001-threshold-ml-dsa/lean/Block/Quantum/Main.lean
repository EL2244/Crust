import Block.Witness.Quantum
import Block.Main
/-! # The theorems on blocks against quantum adversaries, over the board and a trusted coin -/
namespace Block.Quantum.Main

theorem played : Played := Quantum.played
theorem covers : Covers := Quantum.covers
theorem lifted : Lifted := Quantum.lifted
theorem solvers : Programs := Quantum.solvers
theorem composes : Composes := composes_of online
theorem secure : Lines := (Quantum.lines_of composes wide_signer).1
theorem at_stock : LinesAtStock := (Quantum.lines_of composes wide_signer).2
theorem stock_losses : Probing := Quantum.probing
theorem added_terms : Small := Quantum.small
theorem cubic : Cubic := Quantum.cubic
theorem in_numbers : Figure := Quantum.figure_of secure
theorem classical_at_stock : ClassicalLines := Quantum.classicalLines Block.secure secure_wide
theorem probes : Witness.Probes := Witness.probes
theorem keeps_call : Witness.KeepsCall := Witness.keepsCall
theorem needs_room : Witness.NeedsRoom := Witness.needsRoom
end Block.Quantum.Main
