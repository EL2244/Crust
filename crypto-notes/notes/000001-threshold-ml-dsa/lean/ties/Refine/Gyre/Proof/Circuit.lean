import Refine.Gyre.Proof.Signs
import Refine.Gyre.Proof.Keys
/-! # The circuit layer: all seven claims -/
namespace Refine.Gyre

theorem circuit_layer : Sizes ∧ Prepares ∧ Generates ∧ Expands ∧ Finishes ∧ FinishesWide ∧ Signs :=
  ⟨sizes_hold, prepares, generates, expands, finishes, finishesWide, signs⟩
end Refine.Gyre
