import Ml87.Glaze.Joined.Proof.Fixed.UnderData
/-! # The bound on group 12 -/
namespace Glaze.Game.Joined.Fix
open Fixed.Third
set_option maxRecDepth 100000

theorem under12 : under groups[12] = true := by decide +kernel

end Glaze.Game.Joined.Fix
