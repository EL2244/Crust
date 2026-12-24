import Glaze.Joined.Proof.Argument.Mirrors
import Glaze.Joined.Proof.Argument.Counted
import Glaze.Joined.Proof.Argument.Rare
import Glaze.Joined.Proof.Argument.Sound
import Glaze.Joined.Proof.Argument.Steady
/-! # The board rarely differs -/
namespace Glaze.Game.Joined.Argument

theorem agrees_of (hF : Lifts) (hK : KeyLifts) (hT : TestSound) : Agrees :=
  agrees_of_parts mirrors counted (rare_of degreeTest mixes points places hT)
    (steady_of hF steps reads_ok stays looks (sound_of degreeTest places points hF hK) owns (pools_of steps reads_ok) (opens_of steps reads_ok))

end Glaze.Game.Joined.Argument
