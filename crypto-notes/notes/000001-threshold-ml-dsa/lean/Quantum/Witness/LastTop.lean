import Quantum.Witness.LastSum
import Quantum.Witness.LastStill
import Quantum.Witness.LastBuilt
/-! # The last controls and witnesses for the model, joined -/
namespace Quantum.Last
theorem controls : Controls := ⟨needsCounted, needsFits, needsRoom, needsStillSlot⟩
theorem witnesses : Witnesses := ⟨leans, follows, masks⟩
end Quantum.Last
