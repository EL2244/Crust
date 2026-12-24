import Rime.Estimates.Repair.Proof.Costs.AskDec
import Rime.Estimates.Repair.Proof.Costs.AskPrf
import Rime.Estimates.Repair.Proof.MoveKemShapeRun
noncomputable section
namespace Rime.Estimates.Repair.Costs
variable [Caps]
theorem lastings : Lastings := fun _ _ c A _ => Moves.Shape.decs_run c A
export Rime.Estimates.Costs (purposed)
theorem asks : Asked := ⟨decaps, lastings, purposed, prfs⟩
end Rime.Estimates.Repair.Costs
