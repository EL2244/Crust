import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 13 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under13 : under groups[13] = true := by decide +kernel

end Glaze.Game.Joined.Fix
