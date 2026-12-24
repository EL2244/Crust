import MoulinHelped.Proof.All
import MoulinHelped.Witness.Controls.GameTooMany
import MoulinHelped.Witness.Controls.RunFit
import MoulinHelped.Witness.Controls.RunJoin
import MoulinHelped.Witness.Controls.RunShow
namespace MoulinHelped.Ablation.Game

theorem showFails : ShowFails := not_opens_of showBeats.1
theorem lockFails : LockFails := not_opens_of showBeats.2
theorem fitFails : FitFails := not_stops_of fitBeats

theorem controlsAll (opens : EarlyOpenings) (stops : CheckSound) : Controls :=
  ⟨same, ⟨opensC_iff.2 opens, showFails⟩, ⟨opensC_iff.2 opens, lockFails⟩, ⟨stopsC_iff.2 stops, fitFails⟩,
    tooManyGame_of opens⟩
theorem controls_held : Controls := controlsAll (opens_of stops_holds redraws) stops_holds
end MoulinHelped.Ablation.Game
