import MoulinUnaided.Proof.Strong.Quantum
import MoulinUnaided.Witness.StrongTwin
import Moulin.IdealSigner.Strong.Main
/-! # The theorems on strong unforgeability of unaided Moulin -/
namespace MoulinUnaided.Strong.Main
open Moulin

theorem to_core : ToCore := toCore_holds
theorem core_simulated : Simulated := simulated
theorem online : Online := online_holds
theorem reduction_counts : Counted := counted
theorem composes : Composes := composes_holds
theorem secure : Secure := composes IdealSigner.Strong.secure_classical
theorem covers_late : Stronger := Witness.Strong.stronger
theorem played : Quantum.Played := Quantum.played
theorem covers : Quantum.Covers := Quantum.covers
theorem lifted : Quantum.Lifted := Quantum.lifted
theorem solvers : Quantum.Solvers := Quantum.solvers
theorem quantum_composes : Quantum.Composes := Quantum.composes
theorem secure_quantum : Quantum.Secure := (quantum_composes IdealSigner.Strong.secure_quantum).1
theorem secure_quantum_figure : Quantum.Figure := (quantum_composes IdealSigner.Strong.secure_quantum).2 IdealSigner.Strong.in_numbers
theorem meets : Witness.Strong.Meets := Witness.Strong.meets
theorem counts : Witness.Late.Counts := Witness.Late.counts
end MoulinUnaided.Strong.Main
