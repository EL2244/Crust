import Quantum.Proof.CoreTop
import Quantum.Proof.BuiltTools
import Quantum.Proof.BuiltTableTop
import Quantum.Proof.BuiltTableWhole
import Quantum.Proof.CloserTop
import Quantum.Witness.Closer
import Quantum.Proof.LoggedTop
import Quantum.Witness.LastTop
/-! # The model with the tools for reductions, Closer, the count of classical calls and the last controls -/
namespace Quantum
theorem core_all : (Real ∧ Formed ∧ UsualCaps ∧ Shadow ∧ Framed ∧ Unroll ∧ Rational ∧ Builds) ∧
    (Bridge ∧ BridgeCounts ∧ FinitePart) ∧ Closer ∧ (Counts ∧ Logged ∧ Under ∧ CutOff) :=
  ⟨model, tools, closer, Log.all.1, Log.all.2.1, Log.all.2.2.1, Log.all.2.2.2.2⟩
end Quantum
