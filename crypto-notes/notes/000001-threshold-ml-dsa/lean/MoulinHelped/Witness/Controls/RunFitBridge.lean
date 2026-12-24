import MoulinHelped.Witness.Controls.RunFitWalk
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit
open Classical Finset Function Shared.Games Moulin.Proof Common
open scoped ENNReal

theorem flows_succ (T : Table G3) (n : ℕ) (j : Party G3) : walkFlows T (n + 1) j =
    feed (walkFlows T n j) (walkReply T n (walkFlows T n)) (walkReply T n (walkFlows T n)).list := rfl

end MoulinHelped.Ablation.Game.Fit
