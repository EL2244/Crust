import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 2 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under2 : under groups[2] = true := by decide +kernel

end Glaze.Game.Joined.Fix
