import MoulinHelped.Witness.Controls.RunFitBad
import MoulinHelped.Witness.Controls.RunFitStarts
import MoulinHelped.Witness.Controls.RunShowSplitTable
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit

theorem splits3 : Splits3 := by
  unfold Splits3 worthC
  exact table_split' noFit true ρ0 μS (fun _ => rfl) _ A3 _
theorem walkRuns : WalkRuns := walkRuns_of
theorem walkGame : WalkGame := walkGame_of'
theorem endsLost : EndsLost := endsLost_of walkRuns walkGame
theorem losesAt : LosesAt := losesAt_of endsLost
theorem badRare3 : BadRare3 := badRare3'
end MoulinHelped.Ablation.Game.Fit
