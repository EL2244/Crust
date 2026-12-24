import MoulinMajority.Witness.PackedControls.GameFitRare
import MoulinMajority.Witness.PackedControls.GameFitRareAny
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem few5 : tq.slots * roots tq ≤ 2125260 := by decide
theorem moves5 : Moves tq shift5 V5 := fun _ hδ T b _ hn => V5_shift hδ T b hn

theorem rare5 : avg (unif (Table G5)) (fun T => if Bad5 T then (1 : ℝ≥0∞) else 0) ≤ 2⁻¹ :=
  (rare_any okq moves5 few5).trans rare_half
end MoulinMajority.Packed.Ablation.Game.Fit
