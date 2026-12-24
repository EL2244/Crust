import MoulinMajority.Witness.PackedControls.GameCover
import MoulinMajority.Witness.PackedControls.GameFit
namespace MoulinMajority.Packed.Ablation.Game

theorem controlsAll (stops : CheckSound) (opens : EarlyOpenings) : Controls := controls_of stops opens Fit.fitBeats Cover.squareBeats
end MoulinMajority.Packed.Ablation.Game
