import MoulinHelped.Witness.Controls.RunShowHub
noncomputable section
namespace MoulinHelped.Ablation.Game

theorem showBeats : ShowBeats := ⟨beats_of_hub showHub_show, beats_of_hub showHub_lock⟩
end MoulinHelped.Ablation.Game
