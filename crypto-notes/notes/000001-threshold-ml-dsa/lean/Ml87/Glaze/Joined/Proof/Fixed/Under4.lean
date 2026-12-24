import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 4 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under4 : under groups[4] = true := by decide +kernel

end Glaze.Game.Joined.Fix
