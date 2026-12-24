import MoulinMajority.Proof.All
import MoulinMajority.Witness.PackedControls.GameAll
namespace MoulinMajority.Packed.Ablation.Game

theorem controls_held : Controls := controlsAll stops_holds (opens_of stops_holds redraws)
end MoulinMajority.Packed.Ablation.Game
