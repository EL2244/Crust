import Glaze.Centred.Game.Proof.Generated.ShiftTop
import Glaze.Centred.Game.Proof.Generated.ShiftArgues
import Glaze.Centred.Game.Proof.Generated.ShiftRealizes
import Glaze.Centred.Game.Proof.Generated.ShiftSessions
import Glaze.Centred.Game.Proof.Generated.ShiftCore
import Glaze.Centred.Game.Proof.Generated.ShiftEnds
import Glaze.Centred.Game.Proof.Generated.PickTop
import Glaze.Centred.Proof.Shifted.Linked
/-! # Glaze with the centred row: a shifted key, the guess of the deal, and the ends at continuous errors -/
namespace Glaze.Centred
open Game Game.Generated

theorem shifted : Shifted := shiftJoin arguesLate realizesLate filledLate callingLate sessionsLate forgesLate failsLate endsLate
theorem picks : Picks := Generated.picks
theorem toContinuous : ToContinuous := toContinuous_of toKeyOnly JointTest.ends
theorem gridLink : GridLink := grid_link
theorem linkCost : LinkCost := link_cost
theorem fractionsBlind : FractionsBlind := fractions_blind
theorem wellDefined : Defined := defined
theorem endsLinked : EndsLinked := endsLinked_of JointTest.ends
theorem shiftedLinked : ShiftedLinked := Generated.shiftedLinked

end Glaze.Centred
