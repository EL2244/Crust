import Block.Sets.Late.Proof.Top
import Block.Sets.Late.Proof.Exact
import Block.Sets.Late.Witness.Closes
/-! # The theorems on blocks at all key sets with late approval -/
namespace Block.Sets.Late.Main
theorem exact : Exact := Late.exact
theorem withheld : Withheld := Late.withheld
theorem to_core : ToCore := toCore_holds
theorem core_simulated : Simulated := simulated
theorem online : Online := online_holds
theorem reduction_counts : Counted := counted
theorem secure : Maps := maps
theorem in_numbers : Figure := figure
theorem played : Played := Late.played
theorem covers : Covers := Late.covers
theorem lifted : Lifted := Late.lifted
theorem solvers : Programs := programs
theorem secure_quantum : QuantumMaps := quantumMaps
theorem quantum_numbers : QuantumFigure := quantumFigure
/-! ## Witnesses and controls -/
theorem signs : Witness.Signs := Witness.signs
theorem reached : Witness.Reached := Witness.reached
theorem probes : Witness.Probes := Witness.probes
theorem parts : Witness.Parts := Witness.parts
theorem closes : Witness.Closes := Witness.closes
end Block.Sets.Late.Main
