import MoulinUnaided.Proof.Released.Quantum
import MoulinUnaided.Witness.Released
import Moulin.IdealSigner.Released.Main
/-! # The theorems on unaided Moulin with late approval -/
namespace MoulinUnaided.Released.Main

theorem exact : Exact := Released.exact
theorem to_core : ToCore := toCore_holds
theorem core_simulated : Simulated := simulated
theorem online : Online := online_holds
theorem reduction_counts : Counted := counted
theorem composes : Composes := composes_holds
theorem played : Quantum.Played := Quantum.played
theorem covers : Quantum.Covers := Quantum.covers
theorem lifted : Quantum.Lifted := Quantum.lifted
theorem solvers : Quantum.Solvers := Quantum.solvers
theorem quantum_composes : Quantum.Composes := Quantum.composes
theorem separates : Witness.Late.Separates := Witness.Late.separates

/-! ## With the bound on the ideal signer put in -/
theorem secure : Secure := composes Moulin.IdealSigner.Released.secure_classical
theorem secure_quantum : Quantum.Secure := (quantum_composes Moulin.IdealSigner.Released.secure_quantum).1
theorem secure_quantum_stock : Quantum.AtStock :=
  (quantum_composes Moulin.IdealSigner.Released.secure_quantum).2.1 Moulin.IdealSigner.Released.at_stock
theorem secure_quantum_figure : Quantum.Figure :=
  (quantum_composes Moulin.IdealSigner.Released.secure_quantum).2.2 Moulin.IdealSigner.Released.in_numbers
theorem programs : Quantum.Programs := solvers Moulin.IdealSigner.Released.solvers_cheap
end MoulinUnaided.Released.Main
