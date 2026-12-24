import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftTop
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftArgues
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftRealizes
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftSessions
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftCore
import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftEnds
import Ml87.Glaze.Centred.Game.Proof.Generated.PickTop
import Ml87.Glaze.Centred.Proof.Shifted.Linked
-- A copy of `Glaze.Centred.Proof.Shifted.Main` at the constants of ML-DSA-87.
/-! # Glaze with the centred row: a shifted key, the guess of the deal, and the ends at continuous errors -/
namespace Ml87.Glaze.Centred
open _root_.Glaze.Game _root_.Glaze.Game.Generated

theorem shifted : Shifted := shiftJoin arguesLate realizesLate filledLate callingLate sessionsLate forgesLate failsLate endsLate
theorem picks : Picks := Generated.picks
theorem toContinuous : ToContinuous := toContinuous_of toKeyOnly JointTest.ends
theorem gridLink : GridLink := grid_link
theorem linkCost : LinkCost := link_cost
theorem fractionsBlind : FractionsBlind := fractions_blind
theorem wellDefined : Defined := defined
theorem endsLinked : EndsLinked := endsLinked_of JointTest.ends
theorem shiftedLinked : ShiftedLinked := Generated.shiftedLinked

end Ml87.Glaze.Centred
