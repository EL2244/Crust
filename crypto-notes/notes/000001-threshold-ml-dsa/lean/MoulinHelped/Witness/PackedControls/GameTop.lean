import MoulinHelped.Proof.All
import MoulinHelped.Witness.PackedControls.GameAll
namespace MoulinHelped.Packed.Ablation.Game

theorem controls_held : Controls := controlsAll stops_holds (opens_of stops_holds redraws)
end MoulinHelped.Packed.Ablation.Game
