import MoulinMajority.Witness.Controls.RunShowWalkSplit
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

abbrev copyMode (T : Table G3) (δ : Party G3 → ℕ → Pair) : Mode G3 (Laws (U1 G3)) :=
  fixedMode (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) T δ

end MoulinMajority.Ablation.Game
