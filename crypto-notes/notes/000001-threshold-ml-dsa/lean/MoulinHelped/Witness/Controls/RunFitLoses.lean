import MoulinHelped.Witness.Controls.RunFitOpen
noncomputable section
namespace MoulinHelped.Ablation.Game.Fit

theorem losesA3 : LosesA3 := losesA3_of splits3 losesAt badRare3

theorem loses : Loses := loses_of losesA3
end MoulinHelped.Ablation.Game.Fit
