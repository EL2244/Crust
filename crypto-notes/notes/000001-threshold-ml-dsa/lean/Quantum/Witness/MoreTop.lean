import Quantum.Witness.MoreHide
import Quantum.Witness.MoreHost
/-! # The controls and small witnesses of Quantum.Witness.ModelClaims, joined -/
namespace Quantum.More
theorem controls : Controls :=
  ⟨needsNorm, needsUnit, needsSlots, needsLayers, needsDepth, needsCount, needsPointwise, needsStill, needsCode⟩
theorem witnesses : Witnesses := ⟨played, unplayed, picked, tabled, stemmed, chased⟩
end Quantum.More
