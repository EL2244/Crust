import Quantum.Proof.BaseTop
import Quantum.Proof.BaseFormTop
import Quantum.Proof.BridgeTop
import Quantum.Proof.Finite
import Quantum.Proof.UnrollSkel
import Quantum.Proof.RationalTop
import Quantum.Witness.GroverTop
import Quantum.Witness.MoreTop
/-! # The model of quantum adversaries: its statements, tools, witnesses and controls -/
namespace Quantum
theorem model : Real ∧ Formed ∧ UsualCaps ∧ Shadow ∧ Framed ∧ Unroll ∧ Rational ∧ Builds :=
  ⟨real_holds, formed, usualCaps, shadow_holds, framed_holds, unroll, rational, builds⟩
theorem tools : Bridge ∧ BridgeCounts ∧ FinitePart := ⟨bridge, bridgeCounts, finitePart⟩
theorem quantum_behaviour : Wit.Finds ∧ Wit.Grover ∧ Wit.Deutsch := ⟨Wit.finds, Wit.grover_holds, Wit.deutsch_holds⟩
end Quantum
