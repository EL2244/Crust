import Refine.MoulinSealedBound.ChosenMoves.Filed.Quantum.Proof
import Refine.MoulinSealedBound.ChosenMoves.Filed.Quantum.Met
/-! # The theorems on the caller in front of the code, against calls in superposition -/
namespace Refine.MoulinSealedBound.ChosenMoves.Filed.Quantum
theorem caller_bounded : Bounded := bounded
theorem layers_run : Fronts := fun _ _ _ blank B => ⟨front_behind B, front_halts blank B⟩
theorem layers_shaped : Shaped := shaped
theorem met : Met := met_holds
end Refine.MoulinSealedBound.ChosenMoves.Filed.Quantum
