import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 11 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under11 : under groups[11] = true := by decide +kernel

end Glaze.Game.Joined.Fix
