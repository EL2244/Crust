import MoulinMajority.Witness.Controls.RunFitOpen
noncomputable section
namespace MoulinMajority.Ablation.Game.Fit

theorem losesA3 : LosesA3 := losesA3_of splits3 losesAt badRare3

theorem loses : Loses := loses_of losesA3
end MoulinMajority.Ablation.Game.Fit
