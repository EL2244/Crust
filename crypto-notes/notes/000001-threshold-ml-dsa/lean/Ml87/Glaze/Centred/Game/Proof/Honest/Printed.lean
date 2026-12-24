import Ml87.Glaze.Centred.Game.Proof.Honest.Path
import Ml87.Glaze.Centred.Game.Proof.Figures.All
import Ml87.Glaze.Centred.Pingo.Scores.Proof.Twist.Top
-- A copy of `Glaze.Centred.Game.Proof.Honest.Printed` at the constants of ML-DSA-87.
/-! # The honest run at the printed rotation -/
namespace Glaze.Game

theorem signsPrinted_from (runs : Runs) (correct : Correct) : SignsPrinted := signsPrinted_of runs correct fun ρ h =>
  let c := Qty.figured .spec Pingo.Scores.specNearHaar ρ h
  ⟨_, _, _, ⟨c.ranges.1, c.ranges.2.1, by norm_num, c.ranges.2.2.2⟩, c.lack, c.tail,
    fun κ x s f l => (c.fail κ x s f l).trans (ENNReal.ofReal_le_ofReal (by norm_num)), c.long⟩

end Glaze.Game
