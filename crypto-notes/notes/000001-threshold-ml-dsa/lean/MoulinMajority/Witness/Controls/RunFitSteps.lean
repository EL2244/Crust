import MoulinMajority.Witness.Controls.RunFitWalk
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

def bodies (T : Table G3) (n : ℕ) (j : Party G3) : Message G3 := sentBody (walkFlows T n j) (ownAt T n j)
def seatOf (c : Fin 4) : Party G3 := ⟨c.val, by have := c.isLt; simp [G3]⟩

end MoulinMajority.Ablation.Game.Fit
