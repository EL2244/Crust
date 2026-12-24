import Glaze.Game.Proof.Argument.Mirrors
import Glaze.Game.Proof.Argument.Counted
import Glaze.Game.Proof.Argument.Rare
import Glaze.Game.Proof.Argument.Steps
import Glaze.Game.Proof.Argument.Sound
import Glaze.Game.Proof.Argument.Pools
import Glaze.Game.Proof.Argument.Steady
/-! # The board rarely differs, and the top of a tree is rarely met -/
namespace Glaze.Game.Argument

theorem agrees_of (_ : Coset) (hD : DegreeTest) (hM : Mixes) (hP : Points) (hL : Places) (hF : Lifts) : Agrees :=
  agrees_of_parts mirrors counted (rare_of hD hM hP hL)
    (steady_of hF steps reads_ok stays looks (sound_of hD hL hP hF) owns (pools_of steps reads_ok) (opens_of steps reads_ok))

end Glaze.Game.Argument
