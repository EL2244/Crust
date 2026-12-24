import MoulinUnaided.WireKeys.Main
import MoulinUnaided.Many.Main
import MoulinUnaided.Sampled.Main
import MoulinUnaided.Adaptive.Main
import Moulin.IdealSigner.Main
/-! # The composed theorems, with the bound on the ideal signer put in

Each theorem varies the first in one or two respects, as its line in `TOPS.txt` says. `MoulinUnaided.Joined.Main` joins the engine. -/
namespace MoulinUnaided
open Moulin

theorem secure : Secure := composes IdealSigner.secure_classical
theorem secure_on_wire : WireSecure := wire_secure secure
theorem secure_on_keys : Exchanges.Secure := exchanges_compose IdealSigner.secure_classical
theorem secure_sampled : SampledSecure := sampled_composes IdealSigner.secure_classical
theorem secure_many : ManySecure := MoulinUnaided.Many.Main.composes IdealSigner.secure_classical
theorem secure_adaptive : Adaptive.Secure := Adaptive.composes IdealSigner.secure_classical
theorem secure_quantum : Quantum.Secure := (Quantum.Main.composes IdealSigner.secure_quantum).1
theorem secure_quantum_stock : Quantum.AtStock := (Quantum.Main.composes IdealSigner.secure_quantum).2.1 IdealSigner.at_stock
theorem secure_quantum_solvers : Quantum.Programs := Quantum.Main.solvers IdealSigner.solvers_cheap
theorem secure_quantum_figure : Quantum.Figure := (Quantum.Main.composes IdealSigner.secure_quantum).2.2 IdealSigner.in_numbers
theorem secure_quantum_many : Quantum.ManySecure := MoulinUnaided.Many.Main.quantum_composes IdealSigner.secure_quantum
end MoulinUnaided
