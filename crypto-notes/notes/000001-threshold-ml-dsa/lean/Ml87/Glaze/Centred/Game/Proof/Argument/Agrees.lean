import Ml87.Glaze.Centred.Game.Proof.Argument.Mirrors
import Ml87.Glaze.Centred.Game.Proof.Argument.Counted
import Ml87.Glaze.Centred.Game.Proof.Argument.Rare
import Ml87.Glaze.Centred.Game.Proof.Argument.Steps
import Ml87.Glaze.Centred.Game.Proof.Argument.Sound
import Ml87.Glaze.Centred.Game.Proof.Argument.Pools
import Ml87.Glaze.Centred.Game.Proof.Argument.Steady
-- A copy of `Glaze.Centred.Game.Proof.Argument.Agrees` at the constants of ML-DSA-87.
/-! # The board rarely differs, and the top of a tree is rarely met -/
namespace Glaze.Game.Argument

theorem agrees_of (_ : Coset) (hD : DegreeTest) (hM : Mixes) (hP : Points) (hL : Places) (hF : Lifts) : Agrees :=
  agrees_of_parts mirrors counted (rare_of hD hM hP hL)
    (steady_of hF steps reads_ok stays looks (sound_of hD hL hP hF) owns (pools_of steps reads_ok) (opens_of steps reads_ok))

end Glaze.Game.Argument
