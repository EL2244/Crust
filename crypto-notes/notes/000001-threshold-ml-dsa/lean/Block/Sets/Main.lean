import Block.Sets.Proof.Core.All
import Block.Sets.Proof.Second.Top
import Block.Sets.Proof.Quantum
import Block.Sets.Witness.Quantum
/-! # The theorems on blocks at all key sets, over ideal preprocessing, a trusted coin and ideal channels -/
namespace Block.Sets.Main
theorem to_core : ToCore := toCore_holds
theorem core_simulated : Simulated := Core.simulated
theorem online : Online := online_of to_core core_simulated
theorem reduction_counts : Counted := counted
theorem secure : Maps := maps_of online
theorem in_numbers : Figure := figure_of secure
theorem played : Quantum.Played := Quantum.played
theorem lifted : Quantum.Lifted := Quantum.lifted
theorem solvers : Quantum.Programs := Quantum.programs
theorem secure_quantum : Quantum.Maps := Quantum.maps_of online
theorem delivers : Witness.Delivers := Witness.delivers
theorem forges : Witness.Forges := Witness.forges
theorem probes : Quantum.Witness.Probes := Quantum.Witness.probes
theorem spells : Witness.Spells := Witness.spells
theorem repeated : Witness.Repeated := Witness.repeated
theorem capped : Witness.Capped := Witness.capped
end Block.Sets.Main
