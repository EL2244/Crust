import MoulinHelped.Witness.PackedControls.GameCover
import MoulinHelped.Witness.PackedControls.GameFit
namespace MoulinHelped.Packed.Ablation.Game

theorem controlsAll (stops : CheckSound) (opens : EarlyOpenings) : Controls := controls_of stops opens Fit.fitBeats Cover.squareBeats
end MoulinHelped.Packed.Ablation.Game
