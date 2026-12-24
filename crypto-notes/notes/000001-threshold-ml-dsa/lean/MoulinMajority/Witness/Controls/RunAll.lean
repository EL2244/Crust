import MoulinMajority.Proof.All
import MoulinMajority.Witness.Controls.GameTooMany
import MoulinMajority.Witness.Controls.RunFit
import MoulinMajority.Witness.Controls.RunJoin
import MoulinMajority.Witness.Controls.RunShow
namespace MoulinMajority.Ablation.Game

theorem showFails : ShowFails := not_opens_of showBeats.1
theorem lockFails : LockFails := not_opens_of showBeats.2
theorem fitFails : FitFails := not_stops_of fitBeats

theorem controlsAll (opens : EarlyOpenings) (stops : CheckSound) : Controls :=
  ⟨same, ⟨opensC_iff.2 opens, showFails⟩, ⟨opensC_iff.2 opens, lockFails⟩, ⟨stopsC_iff.2 stops, fitFails⟩,
    tooManyGame_of opens⟩
theorem controls_held : Controls := controlsAll (opens_of stops_holds redraws) stops_holds
end MoulinMajority.Ablation.Game
