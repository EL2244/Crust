import MoulinMajority.Witness.Controls.RunShowHub
noncomputable section
namespace MoulinMajority.Ablation.Game

theorem showBeats : ShowBeats := ⟨beats_of_hub showHub_show, beats_of_hub showHub_lock⟩
end MoulinMajority.Ablation.Game
